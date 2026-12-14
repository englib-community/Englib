# Screening hit certificates

| `kind` | Claim |
|---|---|
| `"screening-hits"` | screening independent samples finds at least one hit with at least a chance, and so does screening more |

A `screening-hits` certificate claims that screening `n` independent samples (soils, strains,
compounds), each active with probability `p`, finds at least one hit with at least a given chance,
and so does screening more (`Englib.EnvironmentalBiotech.Screening`): the chance is `1 − (1 − p)ⁿ`.
Units: probabilities.

**What it does not prove**: independent samples with the same chance of being active, and an assay
with no false negatives.

Schema: [`schemas/screening-hits.schema.json`](../../schemas/screening-hits.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/Screening.lean`,
`Englib/Cert/EnvironmentalBiotech/ScreeningHits.lean`.
