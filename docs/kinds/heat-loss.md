# Heat loss certificates

| `kind` | Claim |
|---|---|
| `"heat-loss"` | the heating of a building is strong enough |

A `heat-loss` certificate gives `room` and `cold` temperatures, the loss per degree `extra` of
joints and air changes, `heating`, the lowest surface temperature `dew`, and `walls` (`area`,
resistances `inside` and `outside` of the air, `layers`). Schema: [`schemas/heat-loss.schema.json`](../../schemas/heat-loss.schema.json);
definitions: `Englib/Building/HeatLoss.lean`, `Englib/Cert/Building/HeatLoss.lean`.

**What it proves**: whenever it is no colder outside than `cold`, the loss is at most `heating` and
every inside surface is at least at `dew`.
