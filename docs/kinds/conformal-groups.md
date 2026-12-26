# Prediction sets with a promise for each class or operating region

| `kind` | Claim |
|---|---|
| `"conformal-groups"` | thresholds calibrated in each group of items give prediction sets that hold the true answer with probability at least `1 − α` within each class or operating region |

The promise of [`conformal-coverage`](conformal-coverage.md) is an average. With 90% overall, a common class may be
covered at 95% and a rare one at 50%; the day at 95% and the night at 70%. This kind calibrates each group apart and
makes the promise to each of them.

```json
{ "kind": "conformal-groups", "by": "class", "risk": 0.25, "groups": [
    { "name": "bolt", "scores": [0.1, 0.4, 0.2], "threshold": 0.4 },
    { "name": "nut", "scores": [0.3, 0.6, 0.5], "threshold": 0.6 } ],
  "tests": [ { "scores": [0.3, 0.7], "label": 0, "set": [0] } ] }
```

| Field | Type | Meaning |
|---|---|---|
| `by` | string | `"class"`: group `y` holds the items whose true answer is `y`, and the answer `y` must meet the threshold of group `y`; `"region"`: the group of an item is known from its input |
| `risk` | rational between 0 and 1 | `α`, for the groups that give none of their own |
| `groups` | list | for each group, the `scores` of the true answers of its calibration items (small when the answer fits), its `threshold`, optionally a `name` and its own `risk` |
| `tests` | list (optional) | items to predict: the `scores` of all the answers, the `group` (for regions), and optionally the true `label` and the claimed `set` |

**What the checker computes.** In a group of `n` items the threshold must have at least `⌈(n + 1) (1 − α)⌉` scores at or
below it. A group too small for that has no threshold, and all its answers are kept: a promise kept by saying nothing.
The report names these groups. With 90% coverage a group needs 9 items. For each test item the checker computes the
prediction set, and refuses a claimed one that differs.

**What it proves**: `Cert.CalibratedGroup.coverage`: for exchangeable pairs (score of the true answer, group), **the
probability that a new item is in the group and has its true answer in the set is at least `1 − α` times the
probability that it is in the group**. The number of calibration items that fall in each group is random, as in
practice, and the proof covers it. `Cert.VerifiedConformalGroups.mem_set` says what the computed sets are.

**What it does not prove**:

- that the data are exchangeable: this is evidence, as for `conformal-coverage`;
- that every calibration item is in its true group;
- anything within a group: a promise for the night is not one for foggy nights. Make it a group, with its own items;
- that the sets are small. A hard group gets large ones: that is the honest answer;
- anything for the calibration items at hand: the promise is an average over calibration sets and new items.

In a simulation with one threshold for all, a region with a tenth of the items had its true answer in the set
61% of the time where 90% was asked; with a threshold for each, 91% (400 calibration items, 20,000 runs).

**Method.** Mondrian conformal prediction: V. Vovk, *Conditional validity of inductive conformal predictors*,
[arXiv:1209.2673](https://arxiv.org/abs/1209.2673).

**Producer.** `conformal_groups_certificate` and `group_threshold` in `python/englib_cert/monitoring.py`. Example:
`examples/python/conformal_service.py`. Schema:
[`schemas/conformal-groups.schema.json`](../../schemas/conformal-groups.schema.json); authoritative definitions:
`Englib/Core/Statistics/ConformalGroups.lean`, `Englib/Cert/Core/Statistics/ConformalGroups.lean`.
