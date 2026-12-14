# Dry infinite slope certificates

| `kind` | Claim |
|---|---|
| `"dry-slope"` | a long dry cohesionless slope stands with a safety factor of at least 1 |

A `dry-slope` certificate claims that a long dry slope of cohesionless material stands, with a
safety factor of at least 1 (`Englib.Resources.Geomechanics.Slope`): exactly when its gradient is at
most the friction coefficient `tan φ`, whatever the depth. Units: kN/m³, m; gradient and friction
have none.

**What it does not prove**: dry, cohesionless and long; water lowers the factor, and the margin
required comes from the code or method used.

Schema: [`schemas/dry-slope.schema.json`](../../schemas/dry-slope.schema.json);
authoritative definitions: `Englib/Resources/Geomechanics/Slope.lean`,
`Englib/Cert/Resources/DrySlope.lean`.
