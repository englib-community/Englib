# Explicit time step certificates

| `kind` | Claim |
|---|---|
| `"explicit-step"` | a time step is stable for the central difference scheme with lumped masses |

Explicit programs (crash, impact, blast, wave propagation) integrate `M ü + K u = 0` with the
central difference scheme `M (uₙ₊₁ − 2 uₙ + uₙ₋₁) + Δt² K uₙ = 0` and lumped (diagonal) masses.
Each step needs no solve, but it must be short enough: the scheme is stable when `Δt² λ < 4`
for every natural mode `K φ = λ M φ`, that is `Δt < 2 / ω_max`. Programs estimate this limit
from element sizes and wave speeds, with a safety factor. An `explicit-step` certificate proves
it for the assembled model.

**The data.** `step` is the time step. `mass` gives the lumped mass of each unknown. `stiffness`
gives the upper triangle of the symmetric stiffness matrix as three arrays: `rows`, `cols`
(`rows[k] ≤ cols[k]`) and `values`, as `scipy.sparse.triu(K).tocoo()` gives them. Each entry
stands for both `K[i][j]` and `K[j][i]`. For a large model, the arrays can be in files (`.npy`,
see [arrays in files](../certificate-format.md)); float values are read as the exact values of
their binary numbers. Schema:
[`schemas/explicit-step.schema.json`](../../schemas/explicit-step.schema.json); definitions:
`Englib/Core/Dynamics/CentralDifference.lean`, `Englib/Cert/Core/Dynamics/ExplicitStep.lean`.

**What the checker tests**, exactly, with fractions: every mass is positive, and for every row
`i`, `Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ`. It adds up the rows in one pass over the entries, so its work grows
linearly with their number. Measured on plates of plane-stress triangles with the arrays in
`.npy` files: 50 720 unknowns (377 228 entries) take about 6 s of CPU time, 502 502 unknowns
(3 758 753 entries) about 70 s with a peak memory of 940 MB; about half of it is reading the
arrays.

**What it proves** (`VerifiedExplicitStep.bound`, `modes`, `stable`):
- there is `Λ` with `Δt² Λ < 4` and `xᵀ K x ≤ Λ xᵀ M x` for every `x`;
- every natural mode has `Δt² λ < 4`;
- the scheme conserves a discrete energy (`CentralDiff.energy_step`), so if `K` is positive
  semidefinite, the steps `uₙ₊₁ − uₙ` of every solution stay bounded, in the mass norm, by one
  constant: the solution does not blow up.

**How tight it is.** The row bound is the exact limit for a uniform mesh of bars. For a mesh of
plane-stress triangles (`examples/python/explicit_step.py`) it proves 83 % of the true limit
(found there by power iteration); programs often use 90 % of their own estimate. A step between
the row bound and the true limit is stable but refused.

**Not checked:** that `K` is positive semidefinite (the model has no part that is unstable on
its own; the stability theorem assumes it), that `M` and `K` are those of the model, and the
effects that change the limit: damping, contact, plasticity and large deformations. The checker
lists these under "evidence still needed".

**Producer.** `explicit_step_certificate` in `python/englib_cert/explicit_step.py`;
`upper_triplets` takes a dense matrix, a dict or a SciPy sparse matrix, and
`row_bound_step` gives the largest step the row bound proves. Example:
`examples/python/explicit_step.py`.
