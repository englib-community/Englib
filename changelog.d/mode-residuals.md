- **`mode-residuals`**: natural frequencies enclosed from computed mode shapes, for models with
  lumped masses.
  - Proved in `Core.Modes.Residual` (Weinstein's bound): with the residual
    `r = K v − μ M v`, some mode has `(λ − μ)² vᵀ M v ≤ rᵀ M⁻¹ r`.
  - The checker computes `r` exactly in one pass over the stiffness and solves no eigenvalue
    problem. It proves that each range holds a frequency, not which one (`mode-frequencies`
    proves the number).
  - Python: `mode_residuals_certificate`, `mode_range`, `residual_sums`; example
    `mode_residuals.py` (a clamped plate, its four lowest frequencies to 6 significant
    digits).
