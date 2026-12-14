# Lake pollutant balance certificates

| `kind` | Claim |
|---|---|
| `"lake-balance"` | a well-mixed lake settles at most at a pollutant concentration, and so with faster decay |

A `lake-balance` certificate claims that a well-mixed lake settles at most at a concentration of a
pollutant, and so with any faster decay (`Englib.Environmental.LakeBalance`): `W / (Q + k V)`.
Units: g/day, m³/day, 1/day, m³, g/m³.

**What it does not prove**: steady state of one mixed tank; stratification and sediment release need
more boxes.

Schema: [`schemas/lake-balance.schema.json`](../../schemas/lake-balance.schema.json);
authoritative definitions: `Englib/Environmental/LakeBalance.lean`,
`Englib/Cert/Environmental/LakeBalance.lean`.
