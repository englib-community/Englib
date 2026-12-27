# Invariant ellipsoid certificates

| `kind` | Claim |
|---|---|
| `"dlti-invariant-ellipsoid"` | a region of starting states that the closed loop never leaves under bounded disturbances, with every command and state within its limits there |
| `"ctlti-invariant-ellipsoid"` | a region of starting states that the closed loop never leaves under bounded disturbances, with every command and state within its limits there |
| `"dlti-switched-invariant-ellipsoid"` | the same for a closed loop that changes among several modes at every step |

An invariant-ellipsoid certificate claims a **safe operating region** for a closed loop. A
controller `u = K x` is designed for a linear model, but a real motor gives at most its rated
force and a real valve opens at most fully. The certificate gives an ellipsoid of starting
states `xᵀ P x ≤ 1` that the motion never leaves, even when a disturbance `w` with `|w|² ≤ μ`
acts at every step (or every instant), and in which every named limit `|h · x| ≤ b` holds: with
the rows of `K`, the commands never exceed the actuator limits, so the linear model stays
valid. Schemas:
[`schemas/dlti-invariant-ellipsoid.schema.json`](../../schemas/dlti-invariant-ellipsoid.schema.json),
[`schemas/ctlti-invariant-ellipsoid.schema.json`](../../schemas/ctlti-invariant-ellipsoid.schema.json);
authoritative definitions: `Englib/Control/InvariantEllipsoid.lean`,
`Englib/Control/InvariantEllipsoid/Continuous.lean`,
`Englib/Cert/Control/InvariantEllipsoid.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-invariant-ellipsoid"` or `"ctlti-invariant-ellipsoid"` | `x[k+1] = A x + B w` or `ẋ = A x + B w` |
| `A`, `B` | `n × n`, `n × m` rationals | the closed loop (`A = A_plant + B_u K`) and the disturbance input (rows of length 0: none) |
| `P` | `n × n` rationals | the ellipsoid `xᵀ P x ≤ 1` |
| `lambda` (discrete) or `alpha` (continuous) | rational | decay factor per step, or decay rate |
| `kappa`, `mu` | rationals | weight of the disturbance, and the bound on `|w|²` |
| `LM`, `DM` | `(n + m) × (n + m)`, `n + m` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0` (states first, then disturbances) |
| `limits` | list of `{name, h, b2, L, D}` | `(h · x)² ≤ b2` in the ellipsoid; `[[b2, hᵀ], [h, P]] = L · diag(D) · Lᵀ`, `D ≥ 0` (the bound first) |

where

- discrete: `M = [[λP − AᵀPA, −AᵀPB], [·, κI − BᵀPB]]`, with `λ, κ ≥ 0` and `λ + κμ ≤ 1`,
  so that `V(x[k+1]) ≤ λ V(x[k]) + κ |w[k]|²` keeps `V ≤ 1`;
- continuous: `M = [[−(AᵀP + PA) − αP, −PB], [·, κI]]`, with `κ ≥ 0` and `κμ ≤ α`, so that
  `V̇ ≤ −αV + κ|w|² ≤ 0` on the boundary `V = 1`;
- each limit: `b2 > 0` and `[[b2, hᵀ], [h, P]] ≽ 0`, which gives `(h · x)² ≤ b2 · xᵀPx`.

**What it proves.** From any `x₀` with `x₀ᵀ P x₀ ≤ 1`, under every disturbance with
`|w|² ≤ μ` at every step (every instant), the state stays in the ellipsoid and
`(h_j · x)² ≤ b_j²` for every limit `j`, at every step `k`
(`Cert.VerifiedInvariantEllipsoid.limit_le`) or, over `ℝ`, every time `t ≥ 0`
(`Cert.VerifiedCTInvariantEllipsoid.limit_le`). Without disturbance, `V` decays like `λᵏ` or
`e^{−αt}` (`InvariantEllipsoidCert.Valid.decay`, `CTInvariantEllipsoidCert.Valid.decay`).
`englib-check` reports the verdict `invariant`, the rate, `mu` and each limit with `b`.

**Operating boxes (`starts`).** An optional `"starts": [[...], ...]` lists
states that must lie in the ellipsoid, for instance the corners of a box of operating states;
each is checked exactly (`sᵀPs ≤ 1`). Since any limit makes `P` positive semidefinite, the
ellipsoid is convex (`Core.QuadForm.Convex`), so the limits hold from **every state in the
convex hull of the starts** (`Cert.VerifiedInvariantEllipsoid.hull_limit_le`,
`Cert.VerifiedSwitchedEllipsoid.hull_limit_le`, and over `ℝ`
`Cert.VerifiedCTInvariantEllipsoid.hull_limit_le`): four corners cover a whole box of positions
and speeds. Several certificates with the same `starts`, each with some of the limits, prove
all their limits together from the hull (each claim holds on its own); this helps when
different limits bind in different directions. A start outside is refused with
`starts[j] = (…) is outside the ellipsoid: xᵀPx = v > 1, so nothing is proved from it`.

**Producing one.** `invariant_ellipsoid_certificate(A, B, limits, mu, P=None, continuous=False)`
(Python, standard library only, exact) takes the closed loop, the disturbance input and a list
of `(name, h, b)`. The shape `P₀` solves the exact Lyapunov equation (or is given); the largest
decay rate of that shape is found by bisection with exact `LDLᵀ`; the disturbance weight is
the trace of a Schur complement, rounded up; and `P₀` is scaled so that the ellipsoid touches
the tightest limit (the largest ellipsoid of this shape). When `μ` is too large for the limits,
it says so and gives the largest `μ` this shape can certify. `ellipsoid_contains(cert, x)` tells
whether a starting state is covered. With `starts=[…]`, when the ellipsoid of the shape `P₀`
misses a start, an LMI search in pure Python looks for another shape: for each rate of a grid
(`λ = 1 − 1/k` in discrete time; multiples of the decay rate of `P₀` for `α`), the ellipsoid
method maximises a common margin of every invariance matrix, every limit matrix and every
`1 − sᵀPs`; the best `P` is rounded to fractions and the certificate built exactly.
`switched_invariant_ellipsoid_certificate` takes `starts` too.
`largest_operating_box(A, B, limits, mu, corners, continuous=False)` scales a box (its
corners) up or down by bisection to the largest the search certifies, and returns the factor
and the certificate; it is the largest found, not a proof that no larger box exists.

**Limits.** The claims hold for the linear closed loop inside the ellipsoid: they show that
the commands never reach saturation from there, not how a saturated system behaves. Nothing is
claimed for a start outside the ellipsoid. Without `starts`, the ellipsoid has the shape of
`P₀`; another shape may cover more starting states. With `starts`, the search finds one
ellipsoid that contains them, not the largest one. The disturbance bound is on `|w|²` at every moment, not on its
energy.

**Error messages.**

| Message | Cause |
|---|---|
| `lambda + kappa·mu = v > 1: a disturbance of size mu could push the state out` | `μ` too large for this `P` (discrete) |
| `kappa·mu = v > alpha: ... could push the state out` | the same in continuous time |
| `the invariance matrix has M[disturbance j, disturbance j] = v < 0: kappa is too small` | `κ` too small |
| `the invariance matrix has M[state i, state i] = v < 0: ... does not decay at lambda` | `λ` too small or `α` too large for this `P` |
| `the invariance matrix of P, ... ≠ LM·diag(DM)·LMᵀ (P is not shown invariant for this closed loop ...)` | invariance not proved (another `A` or `B`, a wrong `P` or factorisation) |
| `limit "name": b2 = v must be positive` | a limit with a zero or negative bound |
| `limit "name": [[b2, hᵀ], [h, P]] ≠ L·diag(D)·Lᵀ: the ellipsoid reaches (h · x)² = r along it, beyond b2` | the ellipsoid crosses this limit (shrink it by scaling `P` up) |
| `limit "name": D[i] is negative` / `DM[i] is negative` | diagonal sign |

**Switched closed loops (`dlti-switched-invariant-ellipsoid`).** When the closed loop changes
at every step among several modes, `x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]` (a payload
picked up and dropped, a command that arrives one or two samples late), one ellipsoid can be
certified for **every** switching sequence. The certificate has a common `P`, `lambda`,
`kappa`, `mu` and `limits`, and `modes`, a list of `{ "A", "B", "LM", "DM" }` with one
invariance factorisation per mode (the same number of disturbance inputs in each). Schema:
[`schemas/dlti-switched-invariant-ellipsoid.schema.json`](../../schemas/dlti-switched-invariant-ellipsoid.schema.json);
definitions: `Englib/Control/InvariantEllipsoid/Switched.lean`. It proves that a state that
starts in the ellipsoid stays in it and every limit holds, at every step, whatever the mode
(`Cert.VerifiedSwitchedEllipsoid.limit_le`). Each mode is checked as a one-mode certificate
first, so a refusal starts with `mode j:` and then the message of the table above.
`switched_invariant_ellipsoid_certificate(modes, limits, mu, P=None)` (Python, exact) tries
as common shape the exact solution of `Σ A_mᵀ P A_m − P = −I`, then each mode's own Lyapunov
matrix, then the result of `common_lyapunov_search`; pass `P` (for instance from an LMI
solver, rounded) when none works. When no common
`P` exists at all, slow switching may still be stable: see
[Dwell time](dlti-dwell-time.md).

**Inputs refused**: a system with no state; a negative `mu` (no disturbance has such a size).
