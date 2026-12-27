# Energy gain (bounded-real) certificates

| `kind` | Claim |
|---|---|
| `"dlti-bounded-real"` | the energy gain (`H∞`) from `w` to `z` is at most `γ` |
| `"ctlti-bounded-real"` | the same in continuous time |

A `dlti-bounded-real` certificate claims that the system
`x[k+1] = A x[k] + B w[k]`, `z[k] = C x[k] + D w[k]` amplifies the energy of a disturbance `w`
by at most `γ²` in its output `z`: from rest, `Σ |z[k]|² ≤ γ² Σ |w[k]|²` for every disturbance
and every horizon. The smallest such `γ` is the `H∞` norm, the peak of the frequency response.
**Inputs refused**: a system with no state.

Schema: [`schemas/dlti-bounded-real.schema.json`](../../schemas/dlti-bounded-real.schema.json);
authoritative definitions: `Englib/Control/HInfinity.lean`,
`Englib/Cert/Control/HInfinity.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-bounded-real"` | required |
| `A`, `B`, `C`, `D` | `n × n`, `n × m`, `p × n`, `p × m` rationals | the system, from disturbance `w` to output `z` |
| `P` | `n × n` rationals | storage matrix, `V(x) = xᵀ P x` |
| `gamma2` | rational | `γ²`, the square of the claimed gain (so that it stays rational) |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LM`, `DM` | `(n+m) × (n+m)`, `n+m` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0`, states first, then inputs |

where `M = [[P − AᵀPA − CᵀC, −(AᵀPB + CᵀD)], [−(BᵀPA + DᵀC), γ² I − BᵀPB − DᵀD]]`.

**What it proves.** The dissipation inequality `V(x[k+1]) + |z[k]|² ≤ V(x[k]) + γ² |w[k]|²`
(`BoundedRealCert.Valid.dissipation`), hence `Σ_{k<N} |z[k]|² ≤ V(x[0]) + γ² Σ_{k<N} |w[k]|²`
for every horizon (`Cert.VerifiedBoundedReal.energy_le`) and, from rest, the gain bound
(`Cert.VerifiedBoundedReal.gain_le`). `englib-check` reports `gamma2` exactly and
`gammaApprox` in floating point.

**Producing one.** `bounded_real_certificate(A, B, C, D)` (Python, standard library only)
finds `γ` by bisection with a floating-point Riccati solver (structure-preserving doubling),
adds a margin of 0.1 %, rounds `P` and `γ²` to fractions and factorises exactly;
`examples/python/hinf.py` compares the result with a frequency sweep.

**Limits.** An upper bound on the gain, not the exact `H∞` norm, and by itself not a proof of
stability (a part of the state that `z` does not see may grow; add a Lyapunov certificate).
An exact linear model only.

**Continuous time (`ctlti-bounded-real`).** The same fields for `ẋ = A x + B w`,
`z = C x + D w` (schema [`schemas/ctlti-bounded-real.schema.json`](../../schemas/ctlti-bounded-real.schema.json),
`Englib/Control/HInfinity/Continuous.lean`), with the continuous bounded-real matrix
`M = [[−(AᵀP + PA) − CᵀC, −(PB + CᵀD)], [−(BᵀP + DᵀC), γ² I − DᵀD]]`. It proves
`V̇ + |z|² ≤ γ² |w|²` at every instant and, from rest, `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²` for every
continuous disturbance and every `T ≥ 0` (`Cert.VerifiedCTBoundedReal.gain_le`, over `ℝ`).
`ct_bounded_real_certificate(A, B, C, D)` maps the system to discrete time by the Cayley
transform (same `H∞` norm, same storage matrix), solves there and checks the continuous
matrix exactly. The rejection message reads `the continuous bounded-real matrix ...`.

**Error messages.**

| Message | Cause |
|---|---|
| `A: expected n rows ...` (and `B`, `C`, `D`, `P`, `L0`, `LM`, ...) | shapes |
| `gamma2 must be ≥ 0` | `γ²` negative |
| `D0[i] is negative` / `DM[i] is negative` | diagonal sign |
| `P ≠ L0·diag(D0)·L0ᵀ` | `P` not certified positive semidefinite |
| `the bounded-real matrix of P and gamma2 ≠ LM·diag(DM)·LMᵀ` | the gain is not proved for this system (too small `γ²`, another system, a wrong factorisation) |
