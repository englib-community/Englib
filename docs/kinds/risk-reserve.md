# Risk reserve certificates

| `kind` | Claim |
|---|---|
| `"risk-reserve"` | a reserve covers the expected cost of the risks of a project |

A `risk-reserve` certificate gives one `probability` and one `cost` per risk, and the `reserve`. Schema:
[`schemas/risk-reserve.schema.json`](../../schemas/risk-reserve.schema.json).

**What it proves**: the expected cost `∑ pᵢ cᵢ` is at most the reserve. This is a common basis, not a bound on what can happen.
