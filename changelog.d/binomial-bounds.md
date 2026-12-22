- New kind `failure-probability-bound`: `n` independent trials with `k` failures show, at
  confidence `1 − α`, that the failure probability is at most a bound (the one-sided
  Clopper–Pearson bound; with no failure, the zero-failure test). Proved for every failure
  probability beyond the bound, on Mathlib's binomial distribution, from a new shared module
  `Englib.Core.Statistics.Binomial`: exact binomial tails and the proof that they decrease as
  the failure probability grows. The `sampling` kind now uses the same module.
