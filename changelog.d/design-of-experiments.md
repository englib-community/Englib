- **New kind `design-of-experiments`** (`Englib.Core.Experiment`): what a plan of tests can estimate for a stated
  linear model (mean, main effects, interactions, powers; any exact levels). For each effect: whether it can be
  estimated, the variance of the estimate as a multiple of that of one test, and the complete list of neglected
  terms that are confused with it. Claims such as "the main effects are clear of the interactions of two factors"
  and the resolution of a plan with two levels are accepted, or refused with the pair that is confused. Proved over
  real random errors: mean and variance of the estimate (`Cert.VerifiedExperiment.integral_estimate`,
  `variance_estimate`), least variance (`Experiment.Problem.variance_le`), and that an effect said not to be
  estimable cannot be found by any method (`not_estimable`).
- Python: `experiment_certificate`, `factorial_plan`, `fractional_plan`, `estimate_effects`. Example:
  `examples/python/screening_plan.py`.
