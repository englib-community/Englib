# Lightweight tie certificates

| `kind` | Claim |
|---|---|
| `"light-tie"` | a tie carrying a force over a length weighs at most a mass, and so does one of any material with a higher specific strength |

A `light-tie` certificate claims that a tie of a material carrying a force over a length weighs at
most a mass (`Englib.Aerospace.LightTie`): the mass is `ρ L F / σ`, and any material with a higher
specific strength `σ / ρ` gives a lighter tie. Units: kg/m³, Pa, m, N, kg.

**What it does not prove**: tension only, with the allowable stress from the design code used;
bending and buckling need other indices.

**Inputs refused**: a negative `length` or `force`.

Schema: [`schemas/light-tie.schema.json`](../../schemas/light-tie.schema.json);
authoritative definitions: `Englib/Aerospace/LightTie.lean`,
`Englib/Cert/Aerospace/LightTie.lean`.
