# Which inputs of a model matter (Sobol' indices)

| `kind` | Claim |
|---|---|
| `"sobol-indices"` | an uncertain input of a polynomial model explains at least, or at most, a share of the variance |

An analysis with uncertain inputs ends with two questions: which input should be measured better,
and which can be fixed at any value of its range. Variance-based sensitivity analysis answers them,
usually by random sampling. For a polynomial model with independent, uniform inputs the indices
are exact fractions, and the checker computes them.

```json
{"kind": "sobol-indices",
 "inputs": [{"name": "wall", "lower": 0.25, "upper": 0.45}, {"name": "difference", "lower": 22, "upper": 26}],
 "model": [{"c": 100, "e": [1, 1]}],
 "indices": [{"input": 0, "firstAtLeast": 0.5}]}
```

- `inputs`: the range of each input, uniformly distributed on it.
- `model`: terms `c · x0^e0 · x1^e1 · …`, one exponent per input.
- `indices`: for an `input` (counted from 0), `firstAtLeast`: alone it explains at least this
  share of the variance; `totalAtMost`: with everything it does together with others it explains
  at most this share, so fixing it loses at most that much.

Limits: 100 inputs, 500 terms, exponents up to 50, and 2000 uses of inputs by terms. Only pairs of
terms that share an input cost anything, so models with few inputs per term are quick.

Proved: `Cert.VerifiedSobol.sound`: the bounds hold for the variances of the conditional means,
as integrals over the input distributions (I. M. Sobol', *Math. Comput. Simulation* 55, 2001;
A. Saltelli et al., *Global Sensitivity Analysis: The Primer*, 2008).
**Verdict:** `sensitivity-bounded`.

Schema: [`schemas/sobol-indices.schema.json`](../../schemas/sobol-indices.schema.json). Python:
`sobol_certificate(inputs, model, indices)`.

**What it does not cover.** Inputs that depend on each other; other distributions than uniform;
the error of a polynomial fitted to a simulation; that the ranges are right.
