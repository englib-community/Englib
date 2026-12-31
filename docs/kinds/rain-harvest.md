# Rainwater harvesting certificates

| `kind` | Claim |
|---|---|
| `"rain-harvest"` | a roof collects at least a demand of rainwater over a period, and so does any larger roof |

A `rain-harvest` certificate claims that a roof collects at least a demand of rainwater over a
period, and so does any larger roof (`Englib.Building.RainHarvest`): it collects `c A R`. Units: m²,
m of rain, m³.

**What it does not prove**: totals over the period; whether a tank bridges the dry months is another
check.

**Inputs refused**: a negative `area` or `rainfall`; `coefficient` outside 0 to 1 (write 90% as
`0.9`).

Schema: [`schemas/rain-harvest.schema.json`](../../schemas/rain-harvest.schema.json);
authoritative definitions: `Englib/Building/RainHarvest.lean`,
`Englib/Cert/Building/RainHarvest.lean`.

<!-- validity -->
**Range of validity** (`rain-harvest`). The numbers `coefficient`, `rainfall` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
