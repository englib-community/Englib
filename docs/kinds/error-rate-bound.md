# Error rate bound certificates

| `kind` | Claim |
|---|---|
| `"error-rate-bound"` | a test set with `k` errors in `n` items shows, at confidence `1 − α`, that a model's error rate is at most a bound |

A certificate of kind `error-rate-bound` gives the test results, as the list `outcomes` (one
entry per test item: `0` correct, `1` error; the checker counts them) or as the counts `items`
(`n`) and `errors` (`k`), then `bound` (`pᵤ`) and `risk` (`α`):

```json
{ "kind": "error-rate-bound", "outcomes": [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], "bound": 0.6,
  "risk": 0.05 }
```

```json
{ "kind": "error-rate-bound", "items": 1000, "errors": 0, "bound": 0.003, "risk": 0.05 }
```

When `outcomes` is given, `items` and `errors` are optional and must agree with it.

Schema: [`schemas/error-rate-bound.schema.json`](../../schemas/error-rate-bound.schema.json);
definitions: `Englib/Core/Statistics/Binomial.lean`,
`Englib/Cert/Core/Statistics/Conformal.lean`.

**What it proves**: the checker counts the errors, computes exactly (a finite sum of fractions)
the probability of at most `k` errors in `n` items when the error rate is `pᵤ`, and requires it
to be at most `α`. Because that probability decreases as the error rate grows
(`Statistics.cdf_antitone`), it is then at most `α` for every error rate `p ≥ pᵤ`
(`VerifiedErrorRateBound.rejects`, on Mathlib's binomial distribution): the test results reject
every such `p` at level `α`, so `pᵤ` is an upper confidence bound of the error rate at level
`1 − α`, and `1 − pᵤ` a lower confidence bound of the accuracy. It holds at every sample size
(no normal approximation). The least such `pᵤ` is the one-sided Clopper–Pearson bound; the
Python producer finds it on a grid, rounded up so that it stays valid
(`error_rate_bound_certificate`). `VerifiedErrorRateBound.counts`: the counts are those of the
listed outcomes.

**What it does not prove**: that the test items are independent draws from the population the
model is used on, and were not used to fit or to select the model; that every item was counted
and judged correctly. It is a statement about the probability of the test results, not that
the error rate is below `pᵤ`: with confidence `1 − α`, in the frequentist sense. Several bounds
claimed from one test set (several metrics, several models) need a correction for
multiplicity, which this kind does not make: divide the risk among the claims.
