# Insurance pool certificates

| `kind` | Claim |
|---|---|
| `"insurance-pool"` | a pool of independent policies keeps the variance of the average loss at most a value, and so does any larger pool |

An `insurance-pool` certificate claims that a pool of `n` independent policies keeps the variance of
the average loss at most a value, and so does any larger pool (`Englib.Finance.Insurance`): the
variance of the average is `v / n`. Units: currency² for the variances.

**What it does not prove**: independent policies with the same variance: correlated losses (storms,
floods, epidemics) pool much less. The premium and the capital needed are other checks.

Schema: [`schemas/insurance-pool.schema.json`](../../schemas/insurance-pool.schema.json);
authoritative definitions: `Englib/Finance/Insurance.lean`,
`Englib/Cert/Finance/InsurancePool.lean`.
