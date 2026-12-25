- **`error-rate-bound`**: a new kind for a model judged on a test set: from the outcomes of the
  test items (counted by the checker) or the counts, an upper confidence bound of the error rate
  at level `1 − α` by the exact binomial tail (at least the one-sided Clopper–Pearson bound, at
  every sample size). `Cert.VerifiedErrorRateBound.rejects`, on Mathlib's binomial distribution.
- **`conformal-coverage`**: a new kind for split conformal prediction (arXiv:2107.07511): from
  the calibration scores, the miscoverage `α` and a threshold, the checker computes the rank
  `⌈(n + 1) (1 − α)⌉`, requires that many scores at or below the threshold, recomputes the
  prediction sets of given test items and counts the true labels they hold. Proved: among any
  numbers, tied or not, at least `k` have fewer than `k` strictly below them
  (`Statistics.le_card_rank_lt`), and for exchangeable scores on any probability space the new
  score is at most the threshold with probability at least `1 − α`
  (`Statistics.exchangeable_coverage`, `Cert.VerifiedConformalCoverage.coverage`);
  exchangeability stays evidence. New module `Englib.Core.Statistics.Conformal`. Python:
  `error_rate_bound_certificate`, `conformal_threshold`, `prediction_set`,
  `conformal_coverage_certificate` (`englib_cert.conformal`); example
  `examples/python/conformal_coverage.py`.
