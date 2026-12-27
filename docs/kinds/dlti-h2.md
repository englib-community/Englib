# H2 norm certificates

| `kind` | Claim |
|---|---|
| `"dlti-h2"` | the squared `H₂` norm is at most `ν` |
| `"ctlti-h2"` | the squared `H₂` norm is at most `ν` |

An `H₂` certificate claims that the squared `H₂` norm of a system is at most `ν`: kick the
system at rest with a unit impulse on each input in turn, and the output responses together
carry an energy of at most `ν`. For random disturbances (independent white noises of unit
intensity) it is the mean square output: the variance of a position under random shaking.
`H∞` bounds the worst disturbance, `H₂` the typical one. Schemas:
[`schemas/dlti-h2.schema.json`](../../schemas/dlti-h2.schema.json),
[`schemas/ctlti-h2.schema.json`](../../schemas/ctlti-h2.schema.json); authoritative
definitions: `Englib/Control/HTwo.lean`, `Englib/Control/HTwo/Continuous.lean`,
`Englib/Cert/Control/HTwo.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-h2"` or `"ctlti-h2"` | `x[k+1] = A x + B w` or `ẋ = A x + B w` |
| `A`, `B`, `C`, `D` | `n × n`, `n × m`, `p × n`, `p × m` rationals | the system, `z = C x + D w`; `D = 0` in continuous time |
| `P` | `n × n` rationals | output-energy matrix, `V(x) = xᵀ P x` |
| `nu` | rational | the claimed bound `ν` on the squared norm |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LM`, `DM` | `n × n`, `n` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0` |

where `M = P − AᵀPA − CᵀC` (discrete) or `M = −(AᵀP + PA) − CᵀC` (continuous), and the
checker also requires `trace(BᵀPB + DᵀD) ≤ ν`.

**What it proves.** Without input, the output energy of every motion is at most `V(x₀)`
(`H2Cert.Valid.free_energy_le`, `CTH2Cert.Valid.free_energy_le`); the impulse responses
`z_j` from rest satisfy `Σ_j Σ_{k<N} |z_j[k]|² ≤ ν` for every horizon
(`Cert.VerifiedH2.impulse_energy_le`) or, over `ℝ`, `Σ_j ∫₀ᵀ |z_j|² ≤ ν` for every `T ≥ 0`
(`Cert.VerifiedCTH2.impulse_energy_le`). `englib-check` reports `nu` and `h2NormApprox`
(`√ν`).

**Producing one.** `h2_certificate(A, B, C, D)` and `ct_h2_certificate(A, B, C)` (Python,
standard library only) solve the Lyapunov equation exactly with `CᵀC + εI`
(`H2_EPSILON = 10⁻⁶`), so `ν` exceeds the exact value by about `ε`.

**Limits.** The deterministic definition (impulse responses) is proved, not the statement
about white noise, which needs probability theory. An upper bound, not the exact norm, and by
itself not a proof of stability. In sampled time, unit noise per step carries `h` times the
energy of continuous unit-intensity noise held for `h` seconds: compare `ν/h` with the
continuous value.

**Error messages.**

| Message | Cause |
|---|---|
| `A: expected n rows ...` (and `B`, `C`, `D`, `P`, `L0`, `LM`, ...) | shapes |
| `D0[i] is negative` / `DM[i] is negative` | diagonal sign |
| `P ≠ L0·diag(D0)·L0ᵀ` | `P` not certified positive semidefinite |
| `P − AᵀPA − CᵀC ≠ LM·diag(DM)·LMᵀ` (or `−(AᵀP + PA) − CᵀC ...`) | `P` does not bound the output energy of this system |
| `trace(BᵀPB + DᵀD) = t > nu = ν: the claimed bound is too small` | `ν` below what `P` proves |
| `D must be 0 in continuous time` | a direct feedthrough makes the continuous `H₂` norm infinite |

**Inputs refused**: a system with no state.
