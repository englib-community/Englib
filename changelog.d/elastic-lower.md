- **`elastic-tri-error`: lower bounds and the effectivity of stress estimates.** Optional
  `lower` (a test displacement and a proved lower bound on the energy of the error) and
  `recovered` (a recovered stress and a proved range for the effectivity index of its
  Zienkiewicz–Zhu estimate), as `tri-error` has for scalar problems.
  - Proved in `Core.FiniteElement.ElasTriLower`: the principle of virtual work and the
    Cauchy–Schwarz inequality for the material give `r² ≤ E · N`.
  - Python: `elastic_tri_lower` (side and inner bubbles for each part of the displacement),
    `elastic_tri_recovered` (patch recovery or averages); example `elastic_zz_effectivity.py`.
