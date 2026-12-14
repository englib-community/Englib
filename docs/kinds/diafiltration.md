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

Schema: [`schemas/diafiltration.schema.json`](../../schemas/diafiltration.schema.json);
authoritative definitions: `Englib/Core/Elementary/Exp.lean`,
`Englib/Cert/IndustrialBiotech/Diafiltration.lean`.
