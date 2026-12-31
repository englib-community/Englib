# Excess cancer risk certificates

| `kind` | Claim |
|---|---|
| `"cancer-risk"` | a chronic exposure gives at most an excess lifetime cancer risk, and so at a lower concentration |

A `cancer-risk` certificate claims that a chronic exposure gives at most an excess lifetime cancer
risk, and so at any lower concentration (`Englib.Environmental.CancerRisk`): the slope factor times
the chronic daily intake `C IR EF ED / (BW AT)`. Units: mg/L or mg/m³, L/day or m³/day, days/year,
years, kg, days, (mg/(kg·day))⁻¹.

**What it does not prove**: the linear low-dose model with the authority's slope factor and exposure
values; the acceptable risk is set by that authority.

**Inputs refused**: a negative `concentration`.

Schema: [`schemas/cancer-risk.schema.json`](../../schemas/cancer-risk.schema.json);
authoritative definitions: `Englib/Environmental/CancerRisk.lean`,
`Englib/Cert/Environmental/CancerRisk.lean`.

<!-- validity -->
**Range of validity** (`cancer-risk`). The numbers `slopeFactor`, `concentration` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
