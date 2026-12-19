- `cohort-convergence` (new kind): a mesh study repeated over a cohort, after Galappaththige et
  al. (2022). Every case's error against its finest mesh, absolute or by the scaled infinity
  norm of a signal, must be within the bound on the chosen mesh, with an optional bound on the
  coefficient of variation (decided exactly, `Englib.Core.Verification.Cohort`). The report
  shows when a single-case study would have accepted a mesh the cohort does not. Python
  `cohort_convergence_certificate`, `cohort_errors`; example `cardiac_cohort_mesh_study.py`.
