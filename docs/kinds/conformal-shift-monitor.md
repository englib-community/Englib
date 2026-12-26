# An alarm for a change in the data of a model in service

| `kind` | Claim |
|---|---|
| `"conformal-shift-monitor"` | from the scores of a model in service, whether an alarm for a change is due and at which item, by a rule that ever raises a false alarm with probability at most `risk` |

A model was validated on some data. In service the data may drift: a lens gets dirty, a supplier changes, a season
passes. The model gives each input a score (its uncertainty, its error when the truth is known, a distance to the
training data), and the monitor watches the scores.

It bets against "nothing has changed". It starts with a wealth of 1. Each new score is ranked among all the earlier
ones, and the monitor bets on the rank. While nothing changes, all ranks are equally likely and no bet gains on average.
Then the probability that the wealth **ever** reaches `1 / risk` is at most `risk` (Ville's inequality), however long
the monitor runs. When it does, that is the alarm.

```json
{ "kind": "conformal-shift-monitor", "rule": "restarting-ranks-v1",
  "reference": [0.2, 0.5, 0.1], "scores": [0.4, 0.3, 0.6], "risk": 0.01 }
```

| Field | Type | Meaning |
|---|---|---|
| `rule` | string | the betting rule, `"restarting-ranks-v1"` |
| `reference` | list of rationals (optional) | the scores of items from when the model was known to work, in order; they are ranked, not bet on |
| `scores` | list of rationals | the scores of the monitored items, in the order they came |
| `ties` | list of integers (optional) | one number per item, the reference ones first, that orders equal scores; needed only when two scores are equal, and then drawn at random |
| `risk` | rational between 0 and 1 | the false-alarm rate |
| `alarm` | integer (optional) | the position in `scores`, from 0, of the item at which the alarm is due; left out when none is due |

Large lists may be given in [binary files](../certificate-format.md).

**Why the certificate holds no bets.** A bet means something only if it was placed before the score was seen, and no
file can show when it was placed. With the scores in hand, anyone can write a list of bets that would have won. So the
bets are not data: the rule has a name, it uses the ranks of earlier items only, and the checker computes every bet
itself. A released rule never changes.

**The rule `restarting-ranks-v1`.** Six constant bets: that the new score is high, or low, with all, half or a quarter
of the stake at risk. When item number `t` (reference items included) has `r` earlier items below it, a bet "high" with
the share `h` at risk multiplies its stake by `1 − h + h (2 r + 1) / t`; a bet "low" counts the earlier items above. At
the monitored item `s`, before its score is seen, each bet receives fresh money from the reserve: the items
`2ᵏ, …, 2ᵏ⁺¹ − 1` share `1 / ((k + 1) (k + 2))` of the starting wealth, equally over the items and the bets. These
shares add up to 1 over all `k`, so there is always fresh money for a shift that starts late. Money is counted in whole
units of `2⁻¹⁰⁰`, rounded down; the rounding is part of the rule and cannot cause a false alarm.

**What the checker computes**: the rank of each item with a balanced tree, the bets and the wealth, until the alarm or
the end of the log. The time is near-linear in the length of the log. It refuses an alarm that is not due, an alarm at
another item, and a missing alarm. It stops at an item with the score and the `ties` number of an earlier one.

**What it proves**:

- `Cert.VerifiedShiftMonitor.due`, `not_due`: the alarm of the rule is due at the given item and at none before it, or
  at no item of the log;
- `Cert.VerifiedShiftMonitor.false_alarm`: **if the items are exchangeable, the probability that the rule ever raises
  an alarm is at most `risk`**. Exchangeable means that permuting the first `n` items does not change their joint
  distribution, for every `n`; independent draws from one distribution are (`ShiftMonitor.exchangeable_of_iIndepFun`).

The second rests on `ShiftMonitor.mul_measure_raised_le` (`Englib/Core/Statistics/ShiftMonitor.lean`), which holds for
any rule that is fair on the ranks, for any distribution, ties and rounding included.

**What must be shown as evidence**:

- that the log is complete and in order. Leaving items out, or starting again after a high wealth, breaks the claim;
- that without a change the items are exchangeable. A daily cycle, repeated items, or items that come in batches from
  one source rank unevenly although nothing is wrong. Monitor a score that does not follow the cycle, or one item per
  batch;
- that the score, the risk and the number of reference items were chosen before the log was seen;
- that the numbers in `ties` were drawn at random, independently of the items. Without them equal scores would favour
  some ranks;
- that one monitor is read. With several, share the risk among them.

**What it does not prove**:

- that this alarm is true. The rate is over logs, before they are seen;
- that nothing changed, when there is no alarm. The rule finds scores that move up or down. It does not find a change
  that leaves the ranks alike, such as scores that only spread out: monitor also the distance from their usual value;
- how soon a change is found. The scores after the change are ranked among all the earlier ones, so they slowly become
  the new normal: a small change after few items may never be found;
- that the model is wrong, or right: only that its scores changed.

**Simulations** (normal scores, invented; `risk` 0.01 except where said). They illustrate, they prove nothing.

- False alarms, nothing changed: 37, 38 and 29 of 4000 logs of 3000 items (no reference items; 100; 100 with scores
  rounded to whole deviations, ties at random), 10 of 1000 logs of 20,000 items. At `risk` 0.1: 315, 338 and 325 of
  4000, 76 of 1000.
- Items from a shift of the mean to the alarm, median (and 90th percentile) of 200 logs with 1000 reference items:

| Shift, in standard deviations | at once | after 1000 items | after 10,000 items |
|---|---|---|---|
| 2 | 12 (14) | 26 (29) | 31 (35) |
| 1 | 20 (32) | 43 (63) | 54 (71) |
| 0.5 | 63 (112) | 131 (197) | 164 (235) |
| 0.25 | 243 (539) | 488 (843) | 527 (776) |

- With 200 reference items and an immediate shift of 0.25, 96 of 200 logs gave no alarm within 5000 items: the new
  scores had become the normal ones.
- Scores that spread out three times more around the same mean: no alarm in 200 logs of 5000 items.

**Method.** Conformal test martingales: V. Vovk, *Testing randomness online*,
[arXiv:1906.09256](https://arxiv.org/abs/1906.09256). Fresh money at every item, with a slowly decreasing allocation:
T. Liu, D. Prinster and F. Orabona, *Monitoring for shifts at unknown times*,
[arXiv:2610.17343](https://arxiv.org/abs/2610.17343). Their monitor compares with a fixed reference sample, so the
scores after the change do not become normal. It needs independent scores with a continuous distribution, and adds the
probability that a confidence band for the reference fails. The rule here needs exchangeability only.

**Producer.** `ShiftMonitor` in `python/englib_cert/monitoring.py` runs in service, item by item, and writes the
certificate; `shift_monitor_certificate` takes a whole log. Example: `examples/python/shift_monitor.py`. Schema:
[`schemas/conformal-shift-monitor.schema.json`](../../schemas/conformal-shift-monitor.schema.json); authoritative
definitions: `Englib/Core/Statistics/ShiftMonitor/Defs.lean`, `Englib/Cert/Core/Statistics/ShiftMonitor.lean`.
