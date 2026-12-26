- **New kind `smoothing-radius`** (`Englib.Core.Statistics.Smoothing`): randomized smoothing. From the answers of a
  classifier of any size to noisy copies of an input, a radius within which its most frequent answer cannot change,
  at a confidence. `Smoothing.stdGaussian_shift_ge` (a set keeps the probability of a half-space when the Gaussian
  is shifted, in any finite dimension), `half_lt_prob`, `Phi_le_PhiUp`; `Cert.VerifiedSmoothing.needs`, `rejects`.
  Python: `smoothing_radius_certificate`, `smoothing_counts`; example `examples/python/smoothed_classifier.py`.
- `error-rate-bound`: above 2000 items, the binomial tail is bounded in integers (`Statistics.cdf_le_binomCdfUp`):
  100,000 items take 0.03 s instead of minutes.
