- **New kind `optimal-design`** (`Englib.Core.Experiment.Optimal`): how far a plan of tests is from the best one for a
  linear model with polynomial terms, on a list of points or on a whole box. Proved: no plan on the domain, whatever its
  points and shares, has an information matrix with a greater determinant than the efficiency allows
  (`Cert.VerifiedOptimal.det_le`), and the same for the greatest variance of the fitted value (`spread_le`,
  `exists_spread_ge`): the useful half of the equivalence theorem of Kiefer and Wolfowitz, with the exact bound
  `p / d` in place of the exponential one. New reusable check that a polynomial is not negative on a box, by the signs of
  its Bernstein coefficients (`Optimal.nonnegOn_sound`).
- Python: `optimal_plan`, `optimal_design_certificate`, `relative_efficiency`, `quadratic_model`. Example:
  `examples/python/optimal_design.py`.
