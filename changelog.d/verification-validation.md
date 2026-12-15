- Verification and validation of simulations, after Oberkampf and Roy (2010):
  `Core.Verification.Order` and kind `order-of-accuracy` (observed order, Eq. (5.22), bounds
  decided with fractions); `Core.Verification.GridConvergence` and kind `grid-convergence`
  (Roache's grid convergence index with the rule of Table 8.1, two or three meshes, proved
  against the real logarithm, power and square root); `Core.Validation.AreaMetric` and kind
  `area-metric` (Eq. (12.52), with probability boxes; the exact sum is proved equal to the
  integral); `Core.Credibility` and kind `pcmm` (predictive capability maturity model, Section
  15.2, colours of Table 15.4, aggregation triple of Eq. (15.1)).
- Neural networks: `Core.NeuralNet` and kind `relu-bounds` (interval bound propagation through a
  feed-forward ReLU network, optional splitting of the input box, refusal outside the range of
  the training inputs).
- Cardiac electrophysiology: `Biomedical.CardiacTestProblems` proves that the exact solutions of
  the FDA test problems (2023, after Pathmanathan and Gray 2014) satisfy the monodomain and
  bidomain equations, the cell model, the boundary and initial conditions, in any dimension;
  kind `cardiac-ep-convergence` checks a solver's convergence to them, computing the exact
  solution with proved bounds (`Core.Elementary.CosPi`: bounds of `cos (π c)`).
- Python producers in `englib_cert.verification`, `englib_cert.neural_net`,
  `englib_cert.cardiac`; examples `mesh_study.py`, `surrogate_bounds.py`,
  `cardiac_verification.py`; guide `docs/research-vv.md`.
- Validation against one experiment: `Core.Validation.Comparison` and kind
  `validation-comparison` (ASME V&V 20-2009 as quoted by Roache 2017: comparison error, validation
  uncertainty by root-sum-square or Roache's conservative Eq. (4), cases 1A and 2*, the model
  error bound `U_val + |E|`, decided with fractions against the real square root).
- Credibility: kind `nasa-credibility` (NASA-STD-7009B, 2024: five capability and six results
  factors, levels 0 to 4, project thresholds and gaps; `Credibility.nasaGap`).
- The published cardiac grid studies of Pathmanathan and Gray (2014, Tables II and III) as
  example certificates (`cardiac_published_studies.py`) and tests; the end time `T = 1` of the
  FDA problems is cited from that paper.
