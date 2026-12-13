# Multiplication factor certificates

| `kind` | Claim |
|---|---|
| `"k-eff-bounds"` | the multiplication factor of a discrete reactor model lies in a bracket |

A `k-eff-bounds` certificate brackets `k` in the discrete criticality problem
`F φ = k M φ`. Schema:
[`schemas/k-eff-bounds.schema.json`](../../schemas/k-eff-bounds.schema.json);
authoritative definitions: `Englib/Resources/Nuclear/KEff.lean`,
`Englib/Cert/Resources/Nuclear/KEff.lean`.

| Field | Type | Meaning |
|---|---|---|
| `loss`, `production` | square matrices of rationals | `M` (leakage, absorption, scattering), `F` (fission) |
| `importance` | rationals | `w`, an approximate adjoint flux |
| `lower`, `upper` | rationals | bracket of `k` |

**What it proves** (`VerifiedKEff.mem_Icc`): every real non-negative, non-zero
flux that solves the problem has its `k` in the bracket. A poor `w` only makes
the bracket wider.

**Limits.** The discrete model only: mesh, cross sections and geometry are not
covered. Existence of a non-negative flux is not proved.

**Error messages**: shape errors, `weighted loss … is not positive`, `lower
bound … not proved`, `upper bound … not proved`.
