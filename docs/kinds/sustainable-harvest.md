# Sustainable harvest certificates

| `kind` | Claim |
|---|---|
| `"sustainable-harvest"` | a steady harvest from a population with logistic growth is at most its largest growth, reached at half the capacity |

A `sustainable-harvest` certificate claims that taking cells (or fish, or biomass) at a steady rate
`h` from a population with logistic growth can go on: `h` is at most the largest growth `r K / 4`,
reached at half the capacity (`Englib.IndustrialBiotech.Growth`). Above it the population always
shrinks (`Growth.harvest`). Units: 1/time for `r`; one amount unit for the capacity; amount per time
for `h`.

**What it does not prove**: logistic growth with a fixed rate and capacity. The harvest can go on
only from a population near half the capacity; a smaller one needs a lower harvest, and real
populations vary.

Schema: [`schemas/sustainable-harvest.schema.json`](../../schemas/sustainable-harvest.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/Growth.lean`,
`Englib/Cert/IndustrialBiotech/Harvest.lean`.
