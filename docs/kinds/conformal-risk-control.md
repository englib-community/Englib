# A parameter that keeps an expected loss within a bound

| `kind` | Claim |
|---|---|
| `"conformal-risk-control"` | with the chosen value of a parameter, the expected loss of a new item is at most `α`, for losses that never grow with the parameter |

Coverage counts misses, one or none per item. Many systems have a loss of another kind: the share of the defects that a
detector overlooks, the part of a road marked wrongly. The system has a parameter (how low the detection threshold is, how
wide a margin is), and a more cautious value never makes the loss larger. Conformal risk control
([arXiv:2208.02814](https://arxiv.org/abs/2208.02814)) chooses the value from calibration items.

```json
{ "kind": "conformal-risk-control", "risk": 0.3, "bound": 1,
  "losses": [[1, 0.5, 0], [0.5, 0, 0], [0, 0, 0], [0.4, 0, 0]], "chosen": 1 }
```

| Field | Type | Meaning |
|---|---|---|
| `risk` | rational | `α`, the bound of the expected loss |
| `bound` | rational | `B`, the largest possible loss of an item |
| `losses` | list of lists of rationals | one row per calibration item: its loss at each value of the parameter, the last value the most cautious |
| `chosen` | integer | the chosen value, by its position from 0 |
| `parameters` | list of rationals (optional) | the values of the parameter, for the report |

**What the checker computes.** Every loss is between 0 and `B`, no loss grows along its row, and the last one is at most
`α`. The losses of the `n` items at the chosen value must satisfy `sum + B ≤ α (n + 1)`, unless the last value is
chosen. The term `B` stands for the unknown loss of the new item. When the choice is refused, the message gives the
first value allowed.

**What it proves**: `Cert.VerifiedRiskControl.risk_control`: for exchangeable items whose losses are as above, and a rule
that chooses the value from the calibration losses in this way, **the expected loss of a new item at the chosen value
is at most `α`** (from `Statistics.exchangeable_risk_control`, for any probability space). `loss_mem`, `loss_antitone`,
`loss_last` and `rule` say that the losses and the choice in the certificate meet its conditions.

**What it does not prove**:

- that a new item's loss is bounded by `B`, never grows, and ends at most at `α`. It holds by construction for the share of
  objects missed, when the last value reports everything or means "do not use the output" with loss 0;
- that the items are exchangeable: this is evidence;
- that the value comes from a rule fixed before the losses were seen, such as the first value allowed;
- anything for one item, or for the calibration items at hand: the bound is for an average over both;
- that the output is useful at the chosen value. A detector that reports everything overlooks nothing.

In a simulation of the example's detector with 40 calibration items and `α` = 0.1, the mean loss at the first value
allowed was 0.063 (20,000 runs).

**Producer.** `conformal_risk_control_certificate` in `python/englib_cert/monitoring.py`. Example:
`examples/python/conformal_service.py`. Schema:
[`schemas/conformal-risk-control.schema.json`](../../schemas/conformal-risk-control.schema.json); authoritative
definitions: `Englib/Core/Statistics/RiskControl.lean`, `Englib/Cert/Core/Statistics/RiskControl.lean`.
