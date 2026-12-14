# Two-asset portfolio risk certificates

| `kind` | Claim |
|---|---|
| `"portfolio-risk"` | a two-asset portfolio has at most a volatility, never more than the weighted volatilities |

A `portfolio-risk` certificate claims that a two-asset portfolio has at most a volatility
(`Englib.Finance.Portfolio`): its variance is at most the square of the volatility claimed, and
never more than that of the weighted volatilities. Units: volatilities over one period, as
fractions.

**What it does not prove**: variance as the measure of risk; fat tails and crisis correlations are
not in it.

Schema: [`schemas/portfolio-risk.schema.json`](../../schemas/portfolio-risk.schema.json);
authoritative definitions: `Englib/Finance/Portfolio.lean`,
`Englib/Cert/Finance/PortfolioRisk.lean`.
