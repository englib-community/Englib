- **`explicit-step`**: a time step is stable for the central difference scheme with lumped
  masses, the scheme of explicit dynamics programs.
  - Proved in `Core.Dynamics.CentralDifference`: the scheme conserves a discrete energy. If
    `xᵀ K x ≤ Λ xᵀ M x` with `Δt² Λ < 4` and `K` is positive semidefinite, the steps of every
    solution stay bounded, and every mode has `Δt² λ < 4`.
  - The checker gets `Λ` from the rows of the stiffness in one pass: `Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ`.
  - The stiffness is given by its upper triangle as three arrays, which can be `.npy` files. For
    plane-stress triangles the row bound proves 83 % of the true limit.
  - A model with 500 000 unknowns and 3.8 million entries checks in about 70 s of CPU time.
  - Python: `explicit_step_certificate`, `upper_triplets`, `row_bound_step`; example
    `explicit_step.py`.
