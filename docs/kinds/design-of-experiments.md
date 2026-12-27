# What a plan of tests can estimate, and what it confuses

| `kind` | Claim |
|---|---|
| `"design-of-experiments"` | which effects of a linear model a plan of tests can estimate, with what variance, and which neglected interactions are confused with each |

Seven settings of a machine may matter, and there is time for eight tests. A good plan changes several
settings at once, and all eight tests then help to find each effect. The price is fixed by the plan, before
any test is made: some effects cannot be told apart. This kind works out the price exactly, and refuses a
plan that is said to separate what it confuses.

## The model

The value measured in a test is assumed to be a **sum of terms, plus a random error**. A term is a number (its
size, unknown) times the levels of some factors: the mean, the main effect of a factor A, the interaction A·B
(the effect of A depends on the level of B), a quadratic effect A².

* The terms in `model` are estimated, by least squares.
* The terms in `neglected` are **assumed to be negligible, but not trusted to be**: the certificate says what
  each does to the estimates if it is not.
* A term in neither list is assumed to be exactly 0. The claims in `clear` are the exception: they cover
  every product of so many factors, listed or not.

## What goes wrong if an interaction is not negligible

In the usual plan of 7 factors in 8 tests, the column of the factor D is the product of those of A and B. In
every test, D and A·B are equal. No calculation can tell which of them moved the result:

> the estimate of D is really **D + A·B + C·E + F·G** (for this plan, up to the names).

If A and B help each other, the plan gives the merit to D. More repeats of the same tests make the wrong answer
more precise. These are the **aliases** of D, and the certificate must list all of them, each with the number
that multiplies it. In other plans the number can be a fraction: in the plan of Plackett and Burman with 12
tests, each interaction adds a third of its size to 9 main effects.

What to do about it: choose a plan where the effects that matter are clear of the interactions that may exist
(`clear`); put a doubtful interaction in the model; or test again with all levels reversed (a *fold-over*),
which frees the main effects. If a bound on the size of the neglected terms is known, the estimate is wrong by
at most the sum of the bounds times the numbers (`Problem.abs_bias_le`).

## The certificate

```json
{ "kind": "design-of-experiments",
  "factors": ["A", "B", "C"],
  "tests": [[-1, -1, 1], [1, -1, -1], [-1, 1, -1], [1, 1, 1]],
  "model": [
    {"effect": [], "variance": 0.25},
    {"effect": ["A"], "variance": 0.25, "aliases": [{"term": ["B", "C"], "times": 1}]},
    {"effect": ["B"], "variance": 0.25, "aliases": [{"term": ["A", "C"], "times": 1}]},
    {"effect": ["C"], "variance": 0.25, "aliases": [{"term": ["A", "B"], "times": 1}]} ],
  "neglected": [["A", "B"], ["A", "C"], ["B", "C"]],
  "clear": [{"effects": 0, "of": 2}],
  "resolution": 3 }
```

| Field | Meaning |
|---|---|
| `tests` | the level of each factor in each test, as exact numbers: −1 and 1 for two levels, 0 for the centre, or any others |
| `model` | the effects to estimate. Each has its `variance`, as a multiple of the variance of one test, and its `aliases`, all the neglected terms that shift it, `times` their size. An effect that these tests cannot estimate has `"estimable": false` instead |
| `neglected` | the terms left out of the model |
| `clear` | claims: every effect of the model with `effects` factors can be estimated and is not shifted by any product of `of` different factors, neglected or not. `{"effects": 1, "of": 2}` says that the main effects are clear of the interactions of two factors |
| `resolution` | for the levels −1 and 1, the smallest number of factors whose product does not sum to 0 over the tests |

A refusal names the pair that is confused: *cooling is not clear of heat·pressure: heat·pressure adds 1 times its
size to the estimate of cooling*.

**What it proves.** With the errors of the tests of mean 0, all of the same variance, and not correlated:

* the mean of each estimate is the size of the effect plus the aliases
  (`VerifiedExperiment.integral_estimate`), and its variance is the one given (`variance_estimate`);
* no other weighting of the measured values that finds the effect exactly has a smaller variance
  (`Problem.variance_le`), and the estimate is the least-squares one (`Problem.eq_estimate_of_normal`);
* an effect said not to be estimable cannot be found by any method: another size of it gives the same mean in
  every test (`not_estimable`);
* the claims in `clear` (`clear_sum`), and for a resolution `R`, that two different products with together
  fewer than `R` factors never bias each other (`sum_mul_word`).

**Resolution.** For a regular fraction of a plan with two levels this is the usual definition, the length of the
shortest word of the defining relation. With III, main effects are confused with interactions of two factors;
with IV, only with those of three, but interactions of two are confused with each other; with V, the main
effects and the interactions of two are all apart. It is defined here for any plan with the levels −1 and 1.

**Centre points and blocks** need nothing special. A centre point is a test with levels 0: it shows whether there
is curvature (the sum of the quadratic effects), not which factor causes it. Two days or two batches are one more
factor with the levels −1 and 1; more than two need several such factors.

**Size of an effect.** With levels −1 and 1, the size in the model is half the change of the result from the low
level to the high one, which many books call the effect.

**What it does not prove.**

* That the model is right: that no other term matters, that a straight line is enough between two levels.
* That an effect is *significant*. **Analysis of variance and significance tests are not covered.** They need the
  distribution of the errors (normal, independent), which a plan cannot show, and they answer another question:
  whether a result could be chance if there were no effect. A small effect that is not significant is not shown
  to be 0. This kind says what the estimates are estimates of, which is true whatever the errors turn out to be,
  and how much of the scatter of a test each one keeps.
* Anything about conditions between or beyond the levels tested.

**After the screening.** A screening plan finds the few inputs that matter.
[`few-tests-validation`](few-tests-validation.md) then proves a bound over a whole domain for those inputs. The
inputs that were dropped do not vanish: keep each at one level in the tests and in use, or count its largest effect
in the uncertainty of the tests. That it looked small in the screening is an estimate, with its aliases, not a
proof. Which plan has the smallest variances for a given number of tests is the subject of
`optimal-design`; interactions of software or product options, where a combination works or fails, are that of
`covering-array`.

**Work.** For `n` tests, `p` effects and `q` neglected terms, about `p · n · (p + q)` products of numbers, and for
each claim of `clear` or `resolution` one column of `n` values for every product of that many factors. With 31
factors all products of 4 are 31,465; the checker refuses more than 20 million products of numbers (about a minute) and says so.

The Python functions are `experiment_certificate`, `factorial_plan`, `fractional_plan` and `estimate_effects`
(the estimates from the measured values). Example:
[`examples/python/screening_plan.py`](../../examples/python/screening_plan.py), with invented data.

Plans and their resolution are tabulated in the NIST/SEMATECH *e-Handbook of Statistical Methods*, section 5.3.3
(<https://doi.org/10.18434/M32189>); the plans with 12 tests are those of R. L. Plackett and J. P. Burman, *The
design of optimum multifactorial experiments*, Biometrika 33 (1946) 305–325
(<https://doi.org/10.1093/biomet/33.4.305>).

Schema:
[`schemas/design-of-experiments.schema.json`](../../schemas/design-of-experiments.schema.json);
authoritative definitions: `Englib/Core/Experiment.lean`, `Englib/Cert/Core/Experiment.lean`.
