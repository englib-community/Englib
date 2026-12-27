# Dwell-time certificates

| `kind` | Claim |
|---|---|
| `"dlti-dwell-time"` | `x[k+1] = A_{s(k)} x[k]` is stable when switches are at least `τ` steps apart |
| `"dlti-dwell-time-disturbance"` | `x[k+1] = A_{s(k)} x + B_{s(k)} w` stays bounded when switches are at least `τ` steps apart and `|w|² ≤ μ` |

A `dlti-dwell-time` certificate claims that `x[k+1] = A_{s(k)} x[k]` decays whenever the modes
switch **slowly enough**: any two switches at least `τ` steps apart. Each mode can be stable
while switching at every step makes the state grow; then no `dlti-switched-lyapunov`
certificate exists, but a dwell time may. Schema:
[`schemas/dlti-dwell-time.schema.json`](../../schemas/dlti-dwell-time.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/DwellTime.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov/DwellTime.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-dwell-time"` | required |
| `epsilon` | rational `> 0` | `V_m(x) ≥ ε ‖x‖²` for every mode |
| `lambda` | rational, `0 ≤ λ ≤ 1` | decay per step in every mode: `A_mᵀ P_m A_m ≼ λ P_m` |
| `jump` | rational `≥ 1` | cost of a switch: `P_b ≼ jump · P_a` |
| `dwell` | integer `≥ 1` | the dwell time `τ`, with `jump · λ^τ < 1` |
| `modes` | list of `{ "A", "P", "L1", "D1", "L2", "D2" }`, at least two | each mode's matrix and Lyapunov matrix, `P − ε I = L1 · diag(D1) · L1ᵀ`, `λ P − Aᵀ P A = L2 · diag(D2) · L2ᵀ` |
| `switches` | list of `{ "from", "to", "L", "D" }` | for every ordered pair of different modes, `jump · P_from − P_to = L · diag(D) · Lᵀ` |

**What it proves.** For every switching sequence whose switches are at least `τ` steps apart,
`V_{s(k)}(x[k]) ≤ jump · θ^{⌊k/τ⌋} V_{s(0)}(x[0])` with `θ = jump · λ^τ < 1`
(`Cert.VerifiedDwellTime.decay_of_dwell`), so every state decays
(`DwellTimeCert.Valid.sq_le_of_dwell`). The Lean library also proves the **average dwell
time** form: at most `N₀ + k/τ` switches before each step `k` give
`V ≤ jump^{N₀} θ^{⌊k/τ⌋} V(x[0])` (`DwellTimeCert.Valid.decay`).

**Producing one.** `dwell_time_certificate(As, dwell=None, Ps=None)` (Python, exact) takes as
shapes the Lyapunov solutions of `A_m / r` for a grid of scales `r` (a small `r` decays fast
but makes switches costly), finds `λ` and `jump` by exact bisection, and keeps the shortest
dwell time. A requested `dwell` that is too short is refused with the shortest one it can
certify.

**Limits.** Sufficient, not necessary: switching faster than `τ` may still be stable. Exact
linear modes, no disturbance. The bound is for the given modes; the switching itself (who
decides, and when) is not modelled.

**Error messages.**

| Message | Cause |
|---|---|
| `modes: a dwell time needs at least two modes` | one mode only |
| `switches: the switch from mode a to mode b is missing` | every ordered pair needs a factorisation |
| `jump·lambda^dwell = v ≥ 1: in τ steps a mode does not win back what a switch costs; … the shortest dwell time is t steps` | `dwell` too short for these `λ` and `jump` |
| `mode j: lambda·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ (mode j does not decay at lambda …)` | `λ` too small, or another `A` |
| `switch a → b: jump·P_a - P_b ≠ L·diag(D)·Lᵀ (… may cost more than jump …)` | `jump` too small |
| `mode j: P - epsilon·I ≠ L1·diag(D1)·L1ᵀ`, `… D[i] is negative` | positivity |

**With disturbances (`dlti-dwell-time-disturbance`).** With a disturbance at every step,
`x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]` and `|w[k]|² ≤ μ`, the state no longer decays to
zero, but a dwell time keeps it **bounded**. The certificate adds `kappa`, `mu`, `level`, and
per mode `B`, and replaces `L2`, `D2` by the invariance factorisation `LM`, `DM` of
`[[λP − AᵀPA, −AᵀPB], [−BᵀPA, κI − BᵀPB]]` (as for an
[invariant ellipsoid](dlti-invariant-ellipsoid.md)),
so that `V_m(A_m x + B_m w) ≤ λ V_m(x) + κ |w|²`. With `λ < 1`, `jump · λ^τ ≤ 1` and
`κ μ ≤ (1 − λ)(1 − jump · λ^τ) · level`, it proves: from `V(x[0]) ≤ level`, for every
switching sequence whose switches are at least `τ` steps apart and every such disturbance,
`V(x[k]) ≤ jump · level` at every step, so `x[k]ᵢ² ≤ (P_{s(k)}⁻¹)ᵢᵢ · jump · level`
(`Cert.VerifiedDisturbedDwell.sq_le`). Schema:
[`schemas/dlti-dwell-time-disturbance.schema.json`](../../schemas/dlti-dwell-time-disturbance.schema.json);
definitions: `Englib/Control/InvariantEllipsoid/DwellTime.lean`. The proof follows the time
since the last switch: right after one, `V` may be `jump · level`; it shrinks at every step, and
after `τ` steps it is back below `level`, ready for the next switch.
`disturbed_dwell_certificate(modes, mu, dwell, Ps=None)` (Python, exact) takes `dwell` as the
machine's specification, the shapes of `dwell_time_certificate`, a few `λ` between the fastest
decay and 1, and keeps the smallest bound on a state. Such bounds are conservative: in the
example the bound is about 13 times the largest state seen in simulation, because one switch
may cost a factor `jump ≈ 33`. Besides the messages above, it refuses with
`kappa·mu = … > (1 − lambda)(1 − jump·lambda^dwell)·level …: between two switches the
disturbance may push V above level; the smallest level these allow is …` (the disturbance too
large, the level too small or the switching too fast), and with
`mode j: the invariance matrix of P, lambda and kappa ≠ LM·diag(DM)·LMᵀ` (another `A` or
`B`, or `κ` too small).

**Inputs refused**: a system with no state.
