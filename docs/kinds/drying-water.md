# Drying certificates

| `kind` | Claim |
|---|---|
| `"drying-water"` | drying a batch from one moisture content to another removes at most a given mass of water |

Drying keeps the dry matter, so a mass `m` dried from the moisture `w₁` to `w₂` (wet basis) loses
`m (w₁ − w₂) / (1 − w₂)` of water (`Englib.OtherEngineering.Drying.removed_eq`). The check is
exact; the theorem also gives the dry matter kept.

**What it does not prove**: moisture on a wet basis (a dry basis gives other numbers); no dry matter lost as dust or
breakage. The energy and the time of drying are other checks.

**Inputs refused**: a negative `mass` or `moistureOut`.

Schema: [`schemas/drying-water.schema.json`](../../schemas/drying-water.schema.json);
authoritative definitions: `Englib/OtherEngineering/Drying.lean`,
`Englib/Cert/OtherEngineering/Drying.lean`.
