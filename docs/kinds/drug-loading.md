# Drug loading certificates

| `kind` | Claim |
|---|---|
| `"drug-loading"` | nanocarriers hold at least a share of drug by mass, and so with any more drug loaded |

A `drug-loading` certificate claims that nanocarriers hold at least a given share of drug by mass,
and so with any more drug loaded (`Englib.IndustrialBiotech.Nanocarrier`): the drug content is `d /
(d + c)` for the drug `d` and the carrier `c`, always below 1. Units: one mass unit; the share is a
fraction.

**What it does not prove**: masses measured after the free drug is washed off. Release, stability
and the dose given are other checks; not medical advice.

Schema: [`schemas/drug-loading.schema.json`](../../schemas/drug-loading.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/Nanocarrier.lean`,
`Englib/Cert/IndustrialBiotech/DrugLoading.lean`.
