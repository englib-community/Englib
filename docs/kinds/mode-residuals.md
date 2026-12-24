# Mode-residuals certificates

| `kind` | Claim |
|---|---|
| `"mode-residuals"` | each claimed range holds a natural frequency of a model with lumped masses, proved from a computed mode shape and its residual |

An eigenvalue solver in floating point returns mode shapes `v` and values `μ = ω²` with
`K v ≈ μ M v`. A `mode-residuals` certificate gives the lumped (diagonal) masses `mass`, the
upper triangle of the symmetric stiffness `stiffness` (`rows`, `cols`, `values`, as for
[`explicit-step`](explicit-step.md)), and `modes`: each with its computed `shape`, its `value`
`μ` and a claimed range `[lo, hi]` in hertz. Schema:
[`schemas/mode-residuals.schema.json`](../../schemas/mode-residuals.schema.json); definitions:
`Englib/Core/Modes/Residual.lean`, `Englib/Cert/Core/Modes/Residuals.lean`.

**What it proves**: the model has a full set of modes, and for each claim, every full set has a
mode whose frequency `√λ / 2π` lies in `[lo, hi]`. The proof is Weinstein's bound: with the
residual `r = K v − μ M v`, some mode has `(λ − μ)² vᵀ M v ≤ rᵀ M⁻¹ r`. Write `v` as a sum of
modes: in `M⁻¹ r` each part is multiplied by `λᵢ − μ`, so the mode with `λ` nearest `μ` is
within the bound.

**What the checker tests**, exactly, with fractions: the masses are positive; `r` from one pass
over the stiffness entries; `0 ≤ lo ≤ hi`, `a ≤ μ ≤ b` and `Σ rᵢ²/mᵢ ≤ min(μ − a, b − μ)² Σ mᵢ vᵢ²`
with `a = (2 π⁺ lo)²`, `b = (2 π⁻ hi)²` (`π⁻ < π < π⁺`, rational bounds). It never solves an
eigenvalue problem, so its work grows linearly with the size of the model times the number of
modes. Measured with one mode on plates of plane-stress triangles, the arrays in `.npy` files:
50 720 unknowns (377 228 entries) take about 5 s of CPU time, 502 502 unknowns (3 758 753
entries) about 64 s with a peak memory of 1.05 GB; about half of it is reading the arrays.

**What it does not prove.** Which mode it is: the ranges are not numbered, and two overlapping
ranges may hold the same mode. [`mode-frequencies`](mode-frequencies.md) proves the number of
each frequency, at the cost of a factorisation of the matrices. Consistent masses (not
diagonal) are not accepted. The frequencies are those of the model given, not of a real
structure.

Python: `mode_residuals_certificate(mass, upper_triplets(K), shapes)` takes float shapes (from
`scipy.linalg.eigh` or `scipy.sparse.linalg.eigsh`), uses the Rayleigh quotient as `μ` and
proposes the narrowest range the check accepts (`mode_range`), rounded outward to 6 significant
digits. Example: `examples/python/mode_residuals.py` (a clamped steel plate, its four lowest
frequencies).
