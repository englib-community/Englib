# Washing stage certificates

| `kind` | Claim |
|---|---|
| `"wash-stages"` | washing solids a number of times leaves at most a share of the solution, and so with more water per wash |

A `wash-stages` certificate claims that washing solids a number of times leaves at most a share of
the solution, and so with more water per wash (`Englib.Resources.Washing`): each ideal wash with the
ratio `r` of water to retained liquor leaves `1 / (1 + r)` of it. Units: ratios and shares have
none.

**What it does not prove**: ideal mixing and the same liquor retained at each wash; counter-current
washing does better.

Schema: [`schemas/wash-stages.schema.json`](../../schemas/wash-stages.schema.json);
authoritative definitions: `Englib/Resources/Washing.lean`,
`Englib/Cert/Resources/Washing.lean`.
