# Sparse system certificates

| `kind` | Claim |
|---|---|
| `"sparse-system"` | the same for a large sparse symmetric model (finite elements, networks), with a rounded Cholesky factor |

A `sparse-system` certificate is for large models `K u = f` whose matrix is sparse, symmetric
and positive definite: finite element models, heat and flow networks. It gives:

- `K`: the rows of `K`, each as a flat list `[column, numerator, column, numerator, …]`, over
  one denominator `den` (columns count from 0);
- `f` and `v`: the right-hand side and the solver's answer, as `{"den": …, "num": [...]}`;
- `mu`: a number `μ > 0` (in any form of an exact fraction, such as `0.5` or `"1/3"`);
- `factor`: the columns of a rounded Cholesky factor `L` of `K − μ' I` (for some `μ' > μ`), each
  as `[row, numerator, …]`, over one denominator `den`;
- `limit` (optional): the largest `|uᵢ|` allowed.

Schema: [`schemas/sparse-system.schema.json`](../../schemas/sparse-system.schema.json).

**How it is checked.** The checker forms the leftover `E = K − μ I − L Lᵀ` exactly (scaled to
whole numbers) and checks that every diagonal entry of `E` is at least the sum of the sizes of
the other entries in its row (counting each entry off the diagonal half in its row and half in
its column). Then `E` never gives a negative energy, so `xᵀ K x ≥ μ |x|²` for every `x`: `K` is
at least `μ` stiff in every direction. From the residual `r = f − K v` follows the bound on the
error (`Englib.SparseSolve.solveOk_sound`).

**What it proves**: the exact solution of `K u = f` exists; in every entry it is within
`|r| / μ` of `v`, and `|uᵢ|` is within its limit.

**Size.** The work grows with the size of the factor: for a model on a flat grid ordered by
nested dissection (what the Python producer does), about `n^1.5`. A plate with 10,000 unknowns
checks in about 15 s with the native checker `englib-check` (the release archives, the
`englib-check` wheels, `lake build englib-check`), and in a few minutes with
`scripts/englib-check`. Models of
solids (3D) have much larger factors.

**Error messages** name the failing part: `factor: K − mu I − L Lᵀ is not diagonally dominant`
(`K` is not that stiff, or the factor has too few digits), or `entry i: |v| plus the error bound
is …; the limit is …`.

**Producer**: `englib_cert.sparse_system_certificate(entries, f, v, limit=...)`. Example:
[`examples/python/sparse_system_plate.py`](../../examples/python/sparse_system_plate.py).
