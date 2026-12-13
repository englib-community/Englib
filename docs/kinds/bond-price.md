# Bond price certificates

| `kind` | Claim |
|---|---|
| `"bond-price"` | a bond is worth at least a given price at a yield, and at any lower yield |

A bond paying a coupon `c` each year and its face value `F` after `n` years is worth
`Σ c / (1 + y)ᵏ + F / (1 + y)ⁿ` at the yield `y` (`Englib.Finance.Bond.price`); a bond whose coupon
equals its yield is worth its face value (`Bond.price_par`). The check is exact; the theorem
covers every lower yield (`Bond.price_anti`).

**What it does not prove**: coupons once a year; no default, taxes or fees; one flat yield for
every maturity. Not financial advice.

Schema: [`schemas/bond-price.schema.json`](../../schemas/bond-price.schema.json);
authoritative definitions: `Englib/Finance/Bond.lean`, `Englib/Cert/Finance/Bond.lean`.
