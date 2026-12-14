# Savings goal certificates

| `kind` | Claim |
|---|---|
| `"savings-goal"` | a sum invested at a compound rate reaches a goal after a number of periods, and so at any higher rate |

A `savings-goal` certificate claims that a sum invested at a rate per period, compounded, reaches a
goal after a number of periods, and so at any higher rate (`Englib.Finance.Savings`): the sum
becomes `P (1 + r)ⁿ`, never less than with simple interest. Units: one currency for the sum and the
goal; the rate per period is a fraction.

**What it does not prove**: a constant rate, compounded each period, with no fees, no taxes, no
withdrawals and no further deposits. Not financial advice.

Schema: [`schemas/savings-goal.schema.json`](../../schemas/savings-goal.schema.json);
authoritative definitions: `Englib/Finance/Savings.lean`,
`Englib/Cert/Finance/SavingsGoal.lean`.
