# Expected credit loss certificates

| `kind` | Claim |
|---|---|
| `"expected-loss"` | a loan's expected loss is at most an amount, and so with any lower probability of default |

An `expected-loss` certificate claims that a loan's expected loss is at most an amount, and so with
any lower probability of default (`Englib.Finance.ExpectedLoss`): `PD · LGD · EAD`. Units:
probabilities and shares as fractions, one currency.

**What it does not prove**: the inputs come from the lender's models; capital for unexpected losses
follows the regulator's own rules.

**Inputs refused**: a negative `exposure`; `probability` or `lossGivenDefault` outside 0 to 1
(write 90% as `0.9`).

Schema: [`schemas/expected-loss.schema.json`](../../schemas/expected-loss.schema.json);
authoritative definitions: `Englib/Finance/ExpectedLoss.lean`,
`Englib/Cert/Finance/ExpectedLoss.lean`.
