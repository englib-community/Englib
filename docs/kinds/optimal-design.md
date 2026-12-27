# How far a plan of tests is from the best one

| `kind` | Claim |
|---|---|
| `"optimal-design"` | no plan of tests on a domain is better than this one, for a stated linear model, by more than a given efficiency |

A curved response is to be fitted: a mean, slopes, interactions, curvatures. Where should the tests be made to find
these coefficients best? To search for the best plan means to look at infinitely many. To check that a plan is close
to the best is much easier: one number shows it, the greatest variance of the fitted value on the domain. The
checker proves a bound on that number, and with it a bound on what **any other plan** could gain. The best plan need
not be known.

## What is compared

The model is a sum of terms with unknown sizes, `y = Σ β_a f_a(x)`, plus the random error of the test. The *information
matrix* of a plan is `M = Σ w_i f(x_i) f(x_i)ᵀ`, where `w_i` is the share of the tests made at the point `x_i`.

* **D-efficiency** is about all the coefficients together: the ratio of the determinants of `M` to the power 1/`p`, for
  `p` terms. With a D-efficiency of 0.8 the best plan would need 0.8 times as many tests for the same precision.
* **G-efficiency** is about the fitted value where it is worst: `f(x)ᵀ M⁻¹ f(x)`, the variance of the fitted value at `x`
  as a multiple of the variance of one test divided by the number of tests. No plan can bring its greatest value below `p`.

If the greatest value of `f(x)ᵀ M⁻¹ f(x)` on the domain is `d`, both efficiencies are at least **`p / d`**. (The bound
often printed for the D-efficiency, `exp(1 − d/p)`, is never better: `Optimal.div_ge_exp`.) The D-efficiency
itself is often higher than the one proved: the usual plan of the example has 0.82, and 0.58 is proved. A claim
near 1 is close to exact; a low one may only mean that the bound is loose.

## The certificate

```json
{ "kind": "optimal-design",
  "factors": [ {"name": "x", "low": -1, "high": 1} ],
  "model": [[], ["x"], ["x", "x"]],
  "tests": [ {"at": [-1], "times": 1}, {"at": [0], "times": 1}, {"at": [1], "times": 1} ],
  "efficiency": 1 }
```

This one says that to fit a parabola on an interval, nothing beats a third of the tests at each end and a third in the
middle.

| Field | Meaning |
|---|---|
| `model` | the terms, each a list of factors: `[]` the mean, `["x"]` a slope, `["x", "x"]` a curvature, `["x", "y"]` an interaction |
| `tests` | the points and the number of tests at each, `times`; or any positive numbers in the same proportion |
| `factors` | each with its `low` and `high`: tests may be made anywhere in this box |
| `candidates` | instead of the box, the list of points where tests may be made: for a domain with a part cut off, or settings that exist only at some values |
| `efficiency` | the claim, above 0 and at most 1 |
| `cells` | for a box, how it is cut for the proof (left out: not at all) |

**What it proves.** For every plan on the domain, whatever its points and shares:

* its determinant times `efficiency` to the power `p` is at most that of this plan (`VerifiedOptimal.det_le`);
* some of its own points has `f(x)ᵀ M⁻¹ f(x)` at least `p` (`exists_spread_ge`), while for this plan it is at most
  `p / efficiency` everywhere (`spread_le`).

A plan with a whole number of tests is a special case, so the claim also holds against the best plan with 13 tests. The
best plan with 13 tests may itself be below 1.

**What it does not prove.**

* That the model is right. **A plan that is the best for a model can be a bad one to find out that the model is wrong**:
  the best plan for a straight line has no test in the middle, and never shows a curvature. Add tests for that, and accept
  the lower efficiency.
* Anything about other aims: one coefficient alone, the mean variance over the domain, few settings that are hard to
  change.
* That the errors have the same variance everywhere and are not correlated. This is assumed.
* That a more even plan does not exist with fewer points: the shares of the best plan need not be unique.

**The proof on a box.** The polynomial `p − e f(x)ᵀ M⁻¹ f(x)`, for the efficiency `e`, must not be negative on the box.
The checker writes it in the distances to the two ends of each interval; if no coefficient is negative, neither is the
polynomial (the coefficients of Bernstein). A factor that appears only through its square is replaced by the square. If the
levels are coded from −1 to 1 and the plan is symmetric, this usually needs no cut; otherwise the box is cut into cells. Give
levels coded from −1 to 1 whenever you can: the efficiency does not depend on the units. For cubic and higher models the exact
best plan has points that are not fractions; claim 0.999 instead of 1.

**Work.** For `p` terms, a list of candidates costs about `p²` products for each point. On a box, each cell needs one coefficient for each
combination of powers: for a quadratic model of `k` factors, 3 to the power `k` for a symmetric plan and 5 to the
power `k` for others. The checker refuses more than 5 million and says so: above 8 factors or so, use a list of
candidates.

**Which plan first.** This kind is for the stage where the factors that matter are known and a curve is to be fitted. To find
those factors among many, see [`design-of-experiments`](design-of-experiments.md). To prove a bound on every point of a
domain from few tests, see [`few-tests-validation`](few-tests-validation.md): a fitted curve is an estimate, not a
bound. Significance tests and the analysis of variance are not covered, for the reasons given in
`design-of-experiments`.

The Python functions are `optimal_plan` (a search; shares, or a whole number of tests), `optimal_design_certificate`,
`relative_efficiency` (one plan against another) and `quadratic_model`. Example:
[`examples/python/optimal_design.py`](../../examples/python/optimal_design.py).

The theorem behind it is known as the *general equivalence theorem*, after J. Kiefer and J. Wolfowitz. A freely
available statement, for a wider class of models, is Theorem 4 of Y. Huang, K. Li, A. Mandal, J. Yang, *ForLion: a new
algorithm for D-optimal designs under general parametric statistical models with mixed factors*, Statistics and
Computing 34 (2024) (<https://doi.org/10.1007/s11222-024-10465-x>, <https://arxiv.org/abs/2309.09367>). On the use of
such plans, see the NIST/SEMATECH *e-Handbook of Statistical Methods*, section 5.5.2
(<https://doi.org/10.18434/M32189>).

Schema:
[`schemas/optimal-design.schema.json`](../../schemas/optimal-design.schema.json);
authoritative definitions: `Englib/Core/Experiment/Optimal.lean`, `Englib/Cert/Core/Experiment/Optimal.lean`.
