# Eclipse battery certificates

| `kind` | Claim |
|---|---|
| `"eclipse-battery"` | a spacecraft battery carries its load through an eclipse within its depth of discharge |

An `eclipse-battery` certificate claims that a spacecraft battery carries its load through an
eclipse within its depth of discharge (`Englib.Aerospace.EclipseBattery`): `P t ≤ d η C`. Units: W,
h, Wh; depth and efficiency are fractions.

**What it does not prove**: one eclipse at constant load; ageing reduces the capacity, and the depth
allowed comes from cycle-life data.

**Inputs refused**: a negative `power`, `eclipse` or `capacity`; `depth` or `efficiency` outside 0
to 1 (write 90% as `0.9`).

Schema: [`schemas/eclipse-battery.schema.json`](../../schemas/eclipse-battery.schema.json);
authoritative definitions: `Englib/Aerospace/EclipseBattery.lean`,
`Englib/Cert/Aerospace/EclipseBattery.lean`.

<!-- validity -->
**Range of validity** (`eclipse-battery`). The numbers `efficiency`, `depth` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
