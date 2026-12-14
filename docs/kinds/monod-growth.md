# Monod growth certificates

| `kind` | Claim |
|---|---|
| `"monod-growth"` | microbes grow at least at a specific rate at a substrate concentration, and at every higher one |

A `monod-growth` certificate claims that microbes grow at least at a given specific rate at a
substrate concentration, and at every higher one (`Englib.IndustrialBiotech.Monod`): the rate is
`μ_max S / (K_s + S)`, never above `μ_max`. Units: 1/h for the rates; one concentration unit for
`K_s` and `S`.

**What it does not prove**: Monod kinetics with one limiting substrate and no inhibition, with
constants measured at the temperature and pH of use.

Schema: [`schemas/monod-growth.schema.json`](../../schemas/monod-growth.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/Monod.lean`,
`Englib/Cert/IndustrialBiotech/MonodGrowth.lean`.
