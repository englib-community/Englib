# An alarm for unusual inputs, with a proved rate of false alarms

| `kind` | Claim |
|---|---|
| `"conformal-alarm"` | an input like the calibration ones raises an alarm with probability at most `α`, within each group, and the inputs that raise one are those listed |

A model answers any input, also one unlike everything it was trained on. A score tells how unusual an input is (its
distance to the training data, the disagreement of several models). From which score on should the system refuse? This
kind sets the threshold so that usual inputs are refused at a known rate.

```json
{ "kind": "conformal-alarm", "risk": 0.25,
  "groups": [ { "scores": [0.1, 0.4, 0.2], "threshold": 0.4 } ],
  "inputs": [ { "score": 0.3 }, { "score": 0.7 } ], "alarms": [1] }
```

| Field | Type | Meaning |
|---|---|---|
| `risk` | rational between 0 and 1 | `α`, the rate of false alarms per input, for the groups that give none of their own |
| `groups` | list | for each group (one is enough), the `scores` of its calibration inputs, large when an input is unusual, its `threshold`, optionally a `name` and its own `risk` |
| `inputs` | list (optional) | the inputs to judge: `score`, and `group` when there are several |
| `alarms` | list of integers (optional) | the positions in `inputs` of those that raise an alarm, in increasing order |

**What the checker computes.** In a group of `n` inputs the threshold must have at least `⌈(n + 1) (1 − α)⌉` scores at or
below it. A group too small for that has no threshold and raises no alarm; the report names it. An input raises an
alarm when its score is above the threshold of its group. The checker refuses a list of alarms that differs.

**What it proves**:

- `Cert.CalibratedGroup.false_alarm`: for exchangeable pairs (score, group), **the probability that a new input is in the
  group and raises an alarm is at most `α` times the probability that it is in the group**. An input exchangeable with
  the calibration ones is not unusual, so such an alarm is false;
- `Cert.CalibratedGroup.pvalue_le`: every input that raises an alarm has a conformal p-value of at most `α`: that share
  of the `n + 1` inputs, itself included, scores as high;
- `Cert.VerifiedConformalAlarm.mem_alarms`: the alarms are exactly the inputs above the threshold of their group.

**What it does not prove**:

- that unusual inputs raise an alarm. That depends on the score. Test it on inputs known to be unusual, and bound the
  rate of misses with [`error-rate-bound`](error-rate-bound.md);
- that a given alarm is true. At `α` = 1%, about 100 in 10,000 usual inputs raise one;
- a rate for the calibration set at hand: it is an average over calibration sets. The alarms of many inputs judged with
  the same calibration set go together;
- that the usual inputs are exchangeable with the calibration ones: this is evidence. To watch for a slow change over
  many inputs, use [`conformal-shift-monitor`](conformal-shift-monitor.md).

**Producer.** `conformal_alarm_certificate` in `python/englib_cert/monitoring.py`. Example:
`examples/python/conformal_service.py`. Schema:
[`schemas/conformal-alarm.schema.json`](../../schemas/conformal-alarm.schema.json); authoritative definitions:
`Englib/Core/Statistics/ConformalGroups.lean`, `Englib/Cert/Core/Statistics/ConformalGroups.lean`.
