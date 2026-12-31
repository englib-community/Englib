# Diafiltration certificates

| `kind` | Claim |
|---|---|
| `"diafiltration"` | washing with a number of diavolumes leaves at most a concentration of a small solute, and so with more |

A `diafiltration` certificate claims that washing with a number of diavolumes leaves at most a
concentration of a small solute, and so with any more (`Englib.IndustrialBiotech.Diafiltration`):
`C₀ e^(−N s)`, with the exponential bounded exactly. Units: concentration units; diavolumes and
sieving have none.

**What it does not prove**: constant-volume diafiltration in a mixed tank with a constant sieving
coefficient.

**Inputs refused**: `sieving` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/diafiltration.schema.json`](../../schemas/diafiltration.schema.json);
authoritative definitions: `Englib/Core/Elementary/Exp.lean`,
`Englib/Cert/IndustrialBiotech/Diafiltration.lean`.

<!-- validity -->
**Range of validity** (`diafiltration`). The numbers `sieving` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
