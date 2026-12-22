# Failure rate bound certificates

| `kind` | Claim |
|---|---|
| `"failure-rate-bound"` | `k` failures in an exposure `T` show, at confidence `1 − α`, that a constant failure rate is at most a bound (a lower bound on the MTBF) |

A certificate of kind `failure-rate-bound` gives `exposure` (`T`: operating hours, kilometres,
demands), `failures` (`k`), `bound` (`λᵤ`, per unit of exposure) and `risk` (`α`):

```json
{ "kind": "failure-rate-bound", "exposure": 50000, "failures": 0, "bound": 0.000046052,
  "risk": 0.1 }
```

Schema: [`schemas/failure-rate-bound.schema.json`](../../schemas/failure-rate-bound.schema.json);
definitions: `Englib/Core/Statistics/Poisson.lean`, `Englib/Cert/Core/Statistics/Poisson.lean`.

**What it proves**: the checker bounds above the probability of at most `k` failures when
`λᵤ T` are expected (a certified upper bound on `e^{−λᵤ T}` times the exact sum
`Σ_{i ≤ k} (λᵤ T)ⁱ / i!`) and requires it to be at most `α`. That probability decreases as the
mean grows (`Statistics.poissonCdf_antitoneOn`, from its derivative `−e^{−m} mᵏ / k!`), so for
every rate `λ ≥ λᵤ`, at most `k` failures has probability at most `α`
(`VerifiedFailureRateBound.rejects`, on Mathlib's Poisson distribution): the observation rejects
every such rate at level `α`, and `λᵤ` is an upper confidence bound on the rate at level
`1 − α` (`1 / λᵤ` a lower bound on the mean time between failures). With no failure the check
is `e^{−λᵤ T} ≤ α`. The Python producer finds the least bound on a grid of means
(`failure_rate_bound`).

**What it does not prove**: that the rate is constant over the exposure (no early failures or
wear-out) and the failures independent (the homogeneous Poisson process), in the conditions of
use; that the whole exposure and every failure were counted. It is a statement about the
observation, with confidence `1 − α` in the frequentist sense.
