# Hot water energy certificates

| `kind` | Claim |
|---|---|
| `"hot-water"` | heating water uses at most an energy, and so does any more efficient heater |

A `hot-water` certificate claims that heating a mass of water uses at most an energy, and so does
any more efficient heater (`Englib.Building.HotWater`): `m c ΔT / η`. Units: kg, J/(kg·K), K, J (or
consistent kWh units).

**What it does not prove**: storage and distribution losses are not counted.

Schema: [`schemas/hot-water.schema.json`](../../schemas/hot-water.schema.json);
authoritative definitions: `Englib/Building/HotWater.lean`,
`Englib/Cert/Building/HotWater.lean`.

<!-- validity -->
**Range of validity** (`hot-water`). The numbers `efficiency` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
