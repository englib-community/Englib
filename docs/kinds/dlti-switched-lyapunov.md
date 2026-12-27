# Switched-system certificates

| `kind` | Claim |
|---|---|
| `"dlti-switched-lyapunov"` | `x[k+1] = A_{s(k)} x[k]` is stable for every switching sequence |

A `dlti-switched-lyapunov` certificate claims that `x[k+1] = A_{s(k)} x[k]` is exponentially
stable for **every** switching sequence `s`: the matrix may change at every step among the
listed modes, and nobody controls which. Schema:
[`schemas/dlti-switched-lyapunov.schema.json`](../../schemas/dlti-switched-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Switched.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`.

**Uncertain parameters.** The proof covers more than the listed modes: every matrix in their
convex hull, even one that changes at every step (`Cert.VerifiedSwitched.robust_sq_le_inv`;
for invariant ellipsoids `Cert.VerifiedSwitchedEllipsoid.robust_limit_le`). For a model affine
in parameters known within bounds, list the models at the corners of the box of parameters
(Python: `parameter_corners`, which checks that the model is affine).

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-switched-lyapunov"` | required |
| `P`, `epsilon`, `rho`, `L1`, `D1` | as for `dlti-lyapunov` | one `P` for every mode; `P − ε I = L1 · diag(D1) · L1ᵀ` |
| `modes` | list of `{ "A", "L2", "D2" }`, at least one | each mode's matrix and `ρ P − Aᵀ P A = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |

**What it proves.** For every switching sequence and every starting state:
`V(x[k]) ≤ ρᵏ V(x[0])`, `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])` (reported as `stateBoundFactors`), and
every state tends to `0` (`Cert.VerifiedSwitched.sq_le_inv`, `.tendsto_zero`). A delay that
changes at every step between `1` and `D` samples is certified by passing the `D` matrices of
`jitterLoop A B K D` (Python: `jitter_loop`) as the modes.

**Finding `P`.** `switched_lyapunov_certificate` tries the exact solution of
`Σ A_mᵀ P A_m − P = −I` and each mode's own Lyapunov equation. These often fail even when a
common `P` exists; it then searches for one (`common_lyapunov_search`, pure Python, no
dependency): the smallest `ρ`, by bisection, for which the ellipsoid method finds `P` with
`I ≼ P ≼ 1000 I` and `ρP − A_mᵀPA_m ≻ 0` in every mode. Each violated constraint gives a cut
through an eigenvector. The search is in floating point and untrusted: `P` is rounded to
fractions and the certificate is built and checked exactly. It takes seconds for a few states
and minutes beyond about eight (`examples/python/digital_controller.py`: 4 states, 2 modes,
about 7 s). A `P` from an LMI solver, rounded to fractions, can still be passed instead. The
same search is the last shape tried by `switched_invariant_ellipsoid_certificate`.

**Limits.** Each mode being stable on its own is not enough, and a common quadratic `V` is
sufficient, not necessary: a system stable under every switching may have no certificate of
this kind. Exact linear modes only; disturbances are not covered yet.

**Error messages** are those of `dlti-lyapunov`, plus `modes: at least one mode is needed`,
`modes[j].A: …` (shapes), `modes[j].D2[i] is negative: … (rho too small for this P)` and
`mode j: rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ (the factorisation does not fit this mode's A)`.

**Inputs refused**: a system with no state.
