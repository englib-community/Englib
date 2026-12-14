# Real interest rate certificates

| `kind` | Claim |
|---|---|
| `"real-rate"` | a nominal rate with an inflation gives at least a real rate (Fisher) |

A `real-rate` certificate claims that a nominal rate with an inflation gives at least a real rate
(`Englib.Finance.RealRate`, Fisher): `r = (i − π) / (1 + π)`, with `(1 + r)(1 + π) = 1 + i`. Units:
rates per period, as fractions.

**What it does not prove**: rates over the same period; the claim is only as good as the inflation
used.

Schema: [`schemas/real-rate.schema.json`](../../schemas/real-rate.schema.json);
authoritative definitions: `Englib/Finance/RealRate.lean`,
`Englib/Cert/Finance/RealRate.lean`.
