# Loan certificates

| `kind` | Claim |
|---|---|
| `"loan"` | equal payments repay a loan in time |

A `loan` certificate gives `amount`, `rate` (per period), `periods` and `payment`. Schema:
[`schemas/loan.schema.json`](../../schemas/loan.schema.json).

**What it proves**: after the last payment nothing is owed. When it fails, the checker gives the payment needed.
