# Earned value forecast certificates

| `kind` | Claim |
|---|---|
| `"earned-value"` | a project's forecast cost at completion stays within a cap |

An `earned-value` certificate claims that a project's forecast cost at completion stays within a cap
(`Englib.Building.EarnedValue`): with the budget `B`, the value earned `V` and the actual cost `C`
so far, the forecast is `B C / V`, above the budget exactly when the cost so far is above the value
earned. Units: one currency.

**What it does not prove**: the cost performance so far holds to the end (`B C / V`); other
forecasts weigh the schedule too, and risks not yet met are not in it.

**Inputs refused**: a negative `actual`.

Schema: [`schemas/earned-value.schema.json`](../../schemas/earned-value.schema.json);
authoritative definitions: `Englib/Building/EarnedValue.lean`,
`Englib/Cert/Building/EarnedValue.lean`.
