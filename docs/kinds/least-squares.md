# Least-squares adjustment certificates

| `kind` | Claim |
|---|---|
| `"least-squares"` | the weighted least-squares values of redundant linear measures are within a tolerance of those given, with the variances of derived quantities and the size of the residuals |

A certificate of kind `least-squares` gives the `unknowns`, the measures as `rows` (a `name`,
`terms` as `[unknown, whole coefficient]`, the `value` read and a whole `weight`), the `unit`
(the variance of a measure of weight 1, so a measure has the variance `unit / weight`), the
adjusted values `x`, their `tolerance`, and optionally the `variances` of derived quantities and a
`fit` limit:

```json
{ "kind": "least-squares", "unknowns": ["length"],
  "rows": [ { "name": "first", "terms": [[0, 1]], "value": 1000, "weight": 1 },
            { "name": "second", "terms": [[0, 1]], "value": 1002, "weight": 1 } ],
  "unit": 1, "x": [1001], "mu": "3/2", "factor": { "cols": [[]] }, "tolerance": 0,
  "variances": [ { "of": [[0, 1]], "z": { "den": 2, "num": [1] }, "atMost": "1/2" } ],
  "fit": 2 }
```

`mu` and `factor` show that the matrix `N = Aᵀ W A` of the normal equations is at least `mu`
stiff, as in [`sparse-system`](sparse-system.md). Each claimed variance comes with an answer `z`
of `N z = c`, where `c` holds the coefficients of the quantity.

Schema: [`schemas/least-squares.schema.json`](../../schemas/least-squares.schema.json);
definitions: `Englib/Core/Optimization/LeastSquares.lean`,
`Englib/Cert/Core/Optimization/LeastSquares.lean`. Python:
`least_squares_certificate(unknowns=..., rows=[(name, terms, value, sigma)], variances=...,
fit=...)`.

**What it proves**: the normal equations have a solution, which makes the weighted sum of squares
least (`LeastSquares.cost_le`); it is within the tolerance of `x` in every entry; `c · x` is a
sum of the values read whose squared coefficients over the weights add up to `c · z`
(`LeastSquares.sum_sensitivity_sq`), so for independent measures its variance is `unit · c · z`,
at most the one claimed; and no residual is more than `fit` standard deviations
(`VerifiedLeastSquares.sound`). The report names the measure furthest from the adjusted values.

**What it does not prove**: that the measures are independent, that their uncertainties are
right, or that none has a systematic error. A small residual does not show that a measure is
right: one that nothing else checks always fits exactly. For what the measures are certain to
reveal, use [`linear-range`](linear-range.md). Coefficients are whole numbers: scale a measure,
its value and its uncertainty together.
