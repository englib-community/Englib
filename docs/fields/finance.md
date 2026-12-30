# Banking, finance and investment (3502)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is the monthly payment enough to repay a loan?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, loan_certificate

good = loan_certificate(amount=200000, rate=F(1, 300), periods=240, payment=1212)
bad = loan_certificate(amount=200000, rate=F(1, 300), periods=240, payment=1100)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

200 000 over 240 months at 4 % a year (1/300 a month). A payment of 1212 repays it; 1100 does not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Finance.Bond` | bond prices | **a bond paying its yield is worth its face value**; higher yields, lower prices |
| `Finance.BreakEven` | break-even point | **the profit is not negative exactly from the break-even quantity on** |
| `Finance.CapitalRatio` | capital ratio of a bank | **the ratio is met exactly while the risk-weighted assets stay below `C / k`** |
| `Finance.CarbonPrice` | is cutting emissions worth it at a carbon price | **a project pays exactly when its cost per tonne is at most the carbon price** |
| `Finance.DiscountedCashFlow` | NPV, IRR, conventional cash flows | IRR in a certified bracket (intermediate value theorem), **unique** and decisive for conventional cash flows |
| `Finance.Endowment` | spending rule of an endowment | **the endowment keeps its value exactly when `(1 + g)(1 - s) ≥ 1`** |
| `Finance.ExpectedLoss` | expected loss of a loan | **a higher probability of default, a larger expected loss** |
| `Finance.Insurance` | premiums and pooling of risks | **more policies, less spread of the average loss** |
| `Finance.Loan` | loans, levelised cost | **the payment repays exactly the loan** |
| `Finance.Parity` | forward exchange rates (interest rate parity) | **at the parity forward rate, investing at home or abroad gives the same** |
| `Finance.Portfolio` | variance of a two-asset portfolio | **diversification never adds risk** |
| `Finance.RealRate` | real rate from a nominal rate and inflation | **Fisher's relation** |
| `Finance.Returns` | compounding of returns | **the compounded growth is at most the square of the mean growth** |
| `Finance.Savings` | savings with compound interest | **compound interest is never less than simple interest** |
