# Biomass yield certificates

| `kind` | Claim |
|---|---|
| `"yield-balance"` | a culture can reach a biomass from its substrate, and no culture with substrate left gives more |

A `yield-balance` certificate claims that a culture can reach a biomass from its substrate
(`Englib.IndustrialBiotech.YieldBalance`): with the yield `Y`, using all the substrate gives `X₀ + Y
S₀`, and no culture with substrate left gives more. Units: g/L, g/g.

**What it does not prove**: a constant yield; maintenance, products, oxygen or another nutrient may
limit growth first.

Schema: [`schemas/yield-balance.schema.json`](../../schemas/yield-balance.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/YieldBalance.lean`,
`Englib/Cert/IndustrialBiotech/YieldBalance.lean`.
