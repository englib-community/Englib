# Sample mean bound certificates

| `kind` | Claim |
|---|---|
| `"sample-mean-bound"` | independent samples of a quantity with known limits show, at confidence `1 − α`, that its true mean is at most (or at least) a bound |

A certificate of kind `sample-mean-bound` gives the limits `low` and `high` of the quantity, the
independent `samples` (from a Monte Carlo simulation or from tests), a `bound` on the true mean,
its `side` (`"upper"` or `"lower"`) and the `risk` `α`:

```json
{ "kind": "sample-mean-bound", "low": 0, "high": 1, "side": "upper", "bound": 0.75, "risk": 0.05,
  "samples": [0.25, 0.5, 0.375, 0.25, 0.5, 0.375, 0.25, 0.5, 0.375, 0.25, 0.5, 0.375] }
```

Schema: [`schemas/sample-mean-bound.schema.json`](../../schemas/sample-mean-bound.schema.json);
definitions: `Englib/Core/Statistics/Hoeffding.lean`,
`Englib/Cert/Core/Statistics/Hoeffding.lean`.

**What it proves**: with `n` samples whose average is `t` inside the bound, the checker requires
`exp(2n t²/(high − low)²) ≥ 1/α`, decided in exact fractions with partial sums of the exponential
series. By Hoeffding's inequality (`Statistics.Hoeffding.tail_le`), if the true mean were beyond
the bound, samples with an average this favourable would then have probability at most `α`
(`VerifiedSampleMeanBound.rejects`), whatever the distribution of the quantity. The samples are
rounded against the claim to a grid of `2^32` steps between `low` and `high`.

**What it does not prove**: that the samples are independent and come from the distribution that
matters (the model of a simulation, the conditions of a test); that none was left out; that the
quantity never leaves `[low, high]`. It bounds the mean, not single values: for the share of
values above a limit, count them and use `failure-probability-bound`. The bound uses only the
limits, not the spread of the samples, so it is cautious when the samples vary little.
