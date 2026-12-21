# Sparse model certificates

| `kind` | Claim |
|---|---|
| `"sparse-model"` | a model with few terms fits measured data within a tolerance, and (optionally) no term can be dropped or no model with fewer terms fits |

A `sparse-model` certificate gives the measured `variables`, a library of candidate `terms`
(monomials: a power of every variable), the `data` (the variables at every point), the
`measured` value at every point, a `tolerance`, the model's `coefficients` (zero for the terms
it does not use), `excluded` sets of terms with `weights` on some points, and the `claim`:
`fits`, `irreducible` or `sparsest`. The checker computes every term at every point from the
data. Schema: [`schemas/sparse-model.schema.json`](../../schemas/sparse-model.schema.json);
definitions: `Englib/Core/SparseModel.lean`, `Englib/Cert/Core/SparseModel.lean`.

**What it proves**:

- `fits`: the model is within the tolerance of every measured value
  (`VerifiedSparseModel.fits'`);
- every excluded set: no model using only its terms fits (`no_fit`): its weights are
  orthogonal to each of its terms and their sum with the measured values exceeds the tolerance
  times the sum of their absolute values (a Farkas certificate);
- `irreducible`: a model that fits with some of the model's terms uses all of them
  (`irreducible'`);
- `sparsest`: every model of the library that fits has at least as many terms
  (`sparsest'`). The checker searches every set of fewer terms (skipping the parts covered by
  one excluded set), and refuses a search of more than ten million sets.

Not checked: the data themselves (measurement error, derivatives estimated from a time series,
which the tolerance must cover), and that the library is the right one. The claims are about
the data and the library given: they do not say that the model is the physical law, nor that
it holds away from the data.
