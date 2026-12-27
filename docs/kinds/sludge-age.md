# Activated sludge certificates

| `kind` | Claim |
|---|---|
| `"sludge-age"` | an activated sludge tank keeps its sludge at least a number of days and its food-to-microorganism ratio at most a value |

A `sludge-age` certificate claims that an activated sludge tank keeps its sludge at least a number
of days and its food-to-microorganism ratio at most a value (`Englib.Chemical.Sludge`): the sludge
age is `V X / (Qw Xw)` and the ratio `Q S₀ / (V X)`. Units: m³, kg/m³, m³/day, days, 1/day.

**What it does not prove**: steady operation, sludge lost with the clarified water neglected; the
ages and ratios asked come from the design method used.

**Inputs refused**: a negative `flow` or `pollution`.

Schema: [`schemas/sludge-age.schema.json`](../../schemas/sludge-age.schema.json);
authoritative definitions: `Englib/Chemical/Sludge.lean`,
`Englib/Cert/Chemical/SludgeAge.lean`.
