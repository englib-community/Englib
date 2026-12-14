# Forward exchange rate certificates

| `kind` | Claim |
|---|---|
| `"forward-rate"` | the forward exchange rate given by interest rate parity lies in a range |

A `forward-rate` certificate claims that the forward exchange rate given by interest rate parity
lies in a range (`Englib.Finance.Parity`): with the spot rate `S` and the interest rates `i` at home
and `j` abroad over the period, the forward rate is `S (1 + i) / (1 + j)`, and at that rate
investing at home or abroad gives the same. Units: home currency per unit of foreign currency; the
rates are fractions for the period.

**What it does not prove**: covered interest parity: no transaction costs, no limits on moving
capital, risk-free rates for the same period. Market forward rates differ by the costs and risks
left out.

Schema: [`schemas/forward-rate.schema.json`](../../schemas/forward-rate.schema.json);
authoritative definitions: `Englib/Finance/Parity.lean`,
`Englib/Cert/Finance/ForwardRate.lean`.
