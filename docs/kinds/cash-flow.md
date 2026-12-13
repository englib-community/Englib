# Cash-flow certificates

| `kind` | Claim |
|---|---|
| `"cash-flow"` | exact NPV; an IRR lies in a bracket (unique for conventional cash flows) |

A `cash-flow` certificate states rational cash flows (end of periods
`0, 1, …`), and optionally a discount rate and an IRR bracket. Schema:
[`schemas/cash-flow.schema.json`](../../schemas/cash-flow.schema.json);
authoritative definitions: `Englib/Finance/DiscountedCashFlow.lean`,
`Englib/Cert/Finance/CashFlow.lean`.

| Field | Type | Meaning |
|---|---|---|
| `cashflows` | rationals | `c 0` (today), `c 1`, … |
| `discountRate` | rational `r > −1` | optional; the checker reports `NPV(r)` exactly |
| `irrBracket` | `[lo, hi]` | optional; checked: `−1 < lo < hi`, `NPV(lo) > 0 > NPV(hi)` |

**What it proves**: an IRR lies in `(lo, hi)` (`VerifiedCashFlow.irr_exists`,
intermediate value theorem over `ℝ`). If the cash flows are conventional (an
outlay, then non-negative cash flows, reported by the checker), the IRR is
unique (`irr_unique`) and every discount rate in `(−1, lo]` gives a positive
NPV (`npv_pos_of_le_lo`). With several sign changes, only existence is
claimed.

**Limits.** End-of-period cash flows, a constant rate, no taxes, inflation or
uncertainty.

**Error messages**: `discountRate must be > -1`, `irrBracket: need -1 < lo < hi`,
`irrBracket: NPV(lo) = … is not > 0`, `irrBracket: NPV(hi) = … is not < 0`.
