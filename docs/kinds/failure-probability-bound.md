# Failure probability bound certificates

| `kind` | Claim |
|---|---|
| `"failure-probability-bound"` | `n` independent trials with `k` failures show, at confidence `1 − α`, that the failure probability is at most a bound |

A certificate of kind `failure-probability-bound` gives `trials` (`n`), `failures` (`k`),
`bound` (`pᵤ`) and `risk` (`α`):

```json
{ "kind": "failure-probability-bound", "trials": 59, "failures": 0, "bound": 0.05, "risk": 0.05 }
```

Schema: [`schemas/failure-probability-bound.schema.json`](../../schemas/failure-probability-bound.schema.json);
definitions: `Englib/Core/Statistics/Binomial.lean`, `Englib/Cert/Core/Statistics/Binomial.lean`.

**What it proves**: the checker computes exactly the probability of at most `k` failures in `n`
trials when the failure probability is `pᵤ`, and requires it to be at most `α`. Because that
probability decreases as the failure probability grows (`Statistics.cdf_antitone`), it is then at
most `α` for every failure probability `p ≥ pᵤ` (`VerifiedFailureProbabilityBound.rejects`, on
Mathlib's binomial distribution): the test results reject every such `p` at level `α`, so `pᵤ` is
an upper confidence bound at level `1 − α`. The least such `pᵤ` is the one-sided
Clopper–Pearson bound; the Python producer finds it on a grid (`failure_probability_bound`),
rounded up so that it stays valid. With no failure, the check is `(1 − pᵤ)^n ≤ α` (the
zero-failure test: 59 trials for 5% at 95%).

**What it does not prove**: that the trials are independent and alike, with one failure
probability, and represent the conditions of use; that every trial and every failure was
counted. It is a statement about the test results, not that the failure probability is below
`pᵤ`: with confidence `1 − α`, in the frequentist sense.
