# Biosorption uptake certificates

| `kind` | Claim |
|---|---|
| `"langmuir-uptake"` | a biosorbent holds at least an uptake at a concentration and above, never more than its capacity |

A `langmuir-uptake` certificate claims that a biosorbent holds at least an uptake at a
concentration, and so at any higher one, never more than its capacity
(`Englib.EnvironmentalBiotech.Langmuir`): `qₘ b C / (1 + b C)`. Units: mg/g, L/mg, mg/L.

**What it does not prove**: equilibrium on one kind of site with constants fitted to tests on this
sorbent and solution.

Schema: [`schemas/langmuir-uptake.schema.json`](../../schemas/langmuir-uptake.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/Langmuir.lean`,
`Englib/Cert/EnvironmentalBiotech/Langmuir.lean`.
