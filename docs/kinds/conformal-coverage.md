# Conformal coverage certificates

| `kind` | Claim |
|---|---|
| `"conformal-coverage"` | a threshold on a model's scores, calibrated on `n` items, gives prediction sets that hold the true answer with probability at least `1 − α` for exchangeable data |

Split conformal prediction (*A Gentle Introduction to Conformal Prediction and
Distribution-Free Uncertainty Quantification*,
[arXiv:2107.07511](https://arxiv.org/abs/2107.07511)): a model gives each candidate answer a
score, small when the answer fits the input (for a classifier, one minus the probability of the
class; for a regression, the absolute error). On `n` calibration items the scores of the true
answers are computed; the threshold `q` is the score of rank `k = ⌈(n + 1) (1 − α)⌉` from the
smallest; the prediction set of a new item is every answer whose score is at most `q`.

A certificate of kind `conformal-coverage` gives `scores` (the calibration scores, exact
numbers), `risk` (`α`) and `threshold` (`q`), and optionally `tests`:

```json
{ "kind": "conformal-coverage",
  "scores": [0.5, 0.1, 0.7, 0.2, 0.2, 0.9, 0.3, 0.7, 0.4], "risk": 0.2, "threshold": 0.7,
  "tests": [ { "scores": [0.1, 0.95, 0.95], "label": 0, "set": [0] },
             { "scores": [0.6, 0.7, 0.8], "label": 2 } ] }
```

Each test item gives the score of every label (the labels are the positions in `scores`, from
0), optionally its true `label`, and optionally the claimed prediction `set` (labels in
increasing order).

Schema: [`schemas/conformal-coverage.schema.json`](../../schemas/conformal-coverage.schema.json);
definitions: `Englib/Core/Statistics/Conformal.lean`,
`Englib/Cert/Core/Statistics/Conformal.lean`.

**What it proves**: the checker computes `k = ⌈(n + 1) (1 − α)⌉`, requires `k ≤ n` (otherwise
the calibration set is too small for this coverage) and counts the calibration scores at or
below `q`: there must be at least `k`, so `q` is at least the score of rank `k` (a larger,
more cautious threshold is accepted; the report says which). Then:

* a score with fewer than `k` calibration scores strictly below it is at most `q`
  (`VerifiedConformalCoverage.covers`);
* among any `n + 1` numbers, tied or not, at least `k` have fewer than `k` of the others
  strictly below them (`Statistics.le_card_rank_lt`, the counting core);
* so, for scores that are exchangeable (permuting the `n` calibration items and the new one
  does not change their joint distribution), the score of the new item's true answer is at
  most the threshold with probability at least `k / (n + 1) ≥ 1 − α`
  (`Statistics.exchangeable_coverage`, `VerifiedConformalCoverage.coverage`, for any
  probability space and any threshold rule that leaves `k` calibration scores at or below
  it): the true answer is in the prediction set.

For each test item, the checker recomputes the prediction set (`Statistics.predictionSet`,
`Statistics.mem_predictionSet`), refuses a claimed `set` that differs, and reports how many of
the given true labels are in their sets (`ConformalCoverageData.covered_eq`).

**What it does not prove**: that the data are exchangeable, which is evidence (independent
draws from the population of use are; data that drift, or a calibration set used to fit the
model, are not); that the scores are those of the deployed model; that the threshold comes
from a rule fixed before the calibration scores were seen (the theorem is about a rule that
leaves `k` calibration scores at or below its threshold on every calibration set, as the score
of rank `k` does; the checker sees one calibration set). The guarantee is marginal:
an average over calibration sets and new items, not a coverage for the calibration set at
hand, for each input or for each class (for a promise to each class or region, see
[`conformal-groups`](conformal-groups.md)). The share of covered test items it reports is a count
on those items, not a bound. Nothing is said about the size of the sets: a poor model gets
large ones.
