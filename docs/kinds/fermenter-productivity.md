# Fermenter productivity certificates

| `kind` | Claim |
|---|---|
| `"fermenter-productivity"` | a batch fermenter makes at least a given product per time, counting the turnaround, and so with any shorter turnaround |

A batch makes `P` in the time `t`, and the fermenter then needs `t₀` to be emptied, cleaned,
sterilised and filled; the productivity is `P / (t + t₀)`
(`Englib.IndustrialBiotech.Fermenter.productivity`). The check is exact; the theorem covers every
shorter turnaround (`Fermenter.productivity_anti`).

**What it does not prove**: every batch the same; failed batches and downstream losses are not counted.

**Inputs refused**: a negative `batchTime` or `turnaround`.

Schema: [`schemas/fermenter-productivity.schema.json`](../../schemas/fermenter-productivity.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/Fermenter.lean`,
`Englib/Cert/IndustrialBiotech/Fermenter.lean`.
