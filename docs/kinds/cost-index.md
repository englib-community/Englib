# Cost index update certificates

| `kind` | Claim |
|---|---|
| `"cost-index"` | a cost brought to another date with a price index stays within a budget, also through any intermediate index |

A `cost-index` certificate claims that a cost brought from one date to another with a price index
stays within a budget (`Englib.Building.CostIndex`): the updated cost is `C I₁ / I₀`, and updating
through any intermediate date gives the same. Units: one currency; the indices have none.

**What it does not prove**: an index matching the kind of work and region, as published by the
issuer named in the contract.

**Inputs refused**: a negative `cost` or `indexTo`.

Schema: [`schemas/cost-index.schema.json`](../../schemas/cost-index.schema.json);
authoritative definitions: `Englib/Building/CostIndex.lean`,
`Englib/Cert/Building/CostIndex.lean`.
