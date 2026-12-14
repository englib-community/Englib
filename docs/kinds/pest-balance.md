# Biological control balance certificates

| `kind` | Claim |
|---|---|
| `"pest-balance"` | a natural enemy holds a pest at most at a level at the balance point, and so does any enemy converting prey better |

A `pest-balance` certificate claims that a natural enemy released against a pest holds the pest at
most at a given level at the balance point, and so does any enemy converting prey more efficiently
(`Englib.EnvironmentalBiotech.PredatorPrey`, Lotka–Volterra): the pest settles at `d / (c b)`.
Units: per time for the rates; pests per area for the level.

**What it does not prove**: the Lotka–Volterra model, in which the populations cycle around the
balance point rather than settle on it; one pest, one enemy, no refuges or other prey.

Schema: [`schemas/pest-balance.schema.json`](../../schemas/pest-balance.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/PredatorPrey.lean`,
`Englib/Cert/EnvironmentalBiotech/PestBalance.lean`.
