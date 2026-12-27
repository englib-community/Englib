# A bound over the whole domain of use from a few tests

| `kind` | Claim |
|---|---|
| `"few-tests-validation"` | a quantity, or the error of a model, stays within given bounds at every point of a box of inputs, from a few tests and assumed trends or greatest slopes |

Real tests are often few: three, or one. A test tells the value at one point, and nothing about the
points between the tests unless something is assumed about them. This kind takes the assumption that an
engineer can most often defend, a range for the **slope** along each input, and works out exactly what
the tests then show everywhere.

* A **trend**: the temperature never falls when the power rises (`minSlope` 0, no `maxSlope`).
* A **greatest slope**: the error of the model changes by at most 0.25 kPa for each L/s (`minSlope`
  −0.25, `maxSlope` 0.25).
* Any mixture, one per input. A slope left out has no limit on that side.

From one test, the quantity at another point is at most the highest value the test allows, plus, for
each input, the most the slopes allow over the distance. Several tests share the work: the domain is cut
into cells, and in each cell one of them proves the bound.

## The slopes are an assumption

**The slopes are a statement about reality. The tests can contradict them; they cannot prove them.**
The checker prints them with every verdict. They may come from:

* physics: a derivation, a conservation law, a formula whose derivative is bounded on the domain
  (bounds on the partial derivatives are enough: `HasSlopes.of_deriv`);
* a more detailed model that is itself trusted, sampled finely, with a margin on the slopes found;
* earlier products of the same family, or a standard that states the trend.

For the **error of a model** the slopes are those of the error, not of the quantity. An error of the
model that comes from a missing effect has the slope of that effect. A trend of the quantity says
nothing about a trend of the error.

When the slope is not known, do not guess a small one because it gives the answer wanted. Ask instead
how large it may be before the claim fails: make the certificate with growing slopes, and judge the
largest that passes. Tests made close together measure a slope at one place, which is a check, not a
proof. If no slope can be defended, this kind has nothing to say, and neither have the tests about the
points between them.

What the checker does for you: it compares every pair of tests and **refuses slopes that two tests
contradict**. When it accepts, some quantity with the assumed slopes agrees with all the tests, so the
claim is never about nothing (`VerifiedFewTests.exists_fit`), and the bound cannot be improved without
another test or a stronger assumption (`FewTests.exists_through`, for tests at exactly known inputs).

## How many tests

The number of tests depends on the kind of assumption far more than on the claim. The table is for
inputs that each run from 0 to 1. With a **trend** along every input, one test at the worst corner
proves an upper bound (a second one, at the opposite corner, proves a lower bound). With only a greatest
**slope** of 1 along every input, and a claim that the error of a model is at most 0.25, when every test
finds an error of exactly 0:

| Inputs | Tests, with trends | Tests on a regular grid, slopes only | No plan can have fewer, slopes only |
|---|---|---|---|
| 1 | 1 | 2 | 2 |
| 2 | 1 | 16 | 8 |
| 3 | 1 | 216 | 48 |
| 4 | 1 | 4,096 | 384 |
| 5 | 1 | 100,000 | 3,840 |
| 6 | 1 | 2,985,984 | 46,080 |

With slopes only, a test covers a region around it, and the share of the domain that such a region fills
shrinks fast with each new input. No method can avoid this: the last column holds for every plan. The
ways out are a trend, a smaller slope, a wider claim, or fewer inputs. `few_tests_plan` gives these
numbers for your problem before any test is made.

**Fewer inputs**: quantities that matter only through dimensionless groups count once per group. List
the groups in `groups`, with the slopes along them, and give the tests and the domain in the physical
inputs. The checker verifies that the groups are a complete set (as in [`pi-groups`](pi-groups.md)) and
encloses them over the domain. A test at another scale then counts, if its groups are right.

## Which test next

`few_tests_certificate` (Python) writes the certificate, or raises `FewTestsNotShown` with the point of
the domain where the tests say the least: **the most useful next test**. Its field `breaks` is `True`
when some quantity with the assumed slopes agrees with all the tests and breaks the claim there: then no
better calculation can help, only a test. Make the tests one at a time and ask again after each: a plan
made in advance assumes the results.

## The certificate

```json
{ "kind": "few-tests-validation",
  "inputs": [
    {"name": "flow", "units": "L/s", "low": 2, "high": 10, "minSlope": -0.25, "maxSlope": 0.25} ],
  "tests": [
    {"at": [4], "measured": 2.55, "uncertainty": 0.2, "predicted": 2.925},
    {"at": [8], "measured": 8.44, "uncertainty": 0.2, "predicted": 8.499} ],
  "maxError": 1.2,
  "highProof": [[0, 6], 0, 1], "lowProof": [[0, 6], 0, 1],
  "quantity": "pressure drop", "units": "kPa" }
```

| Field | Meaning |
|---|---|
| `inputs` | each input with its `low` and `high` in the domain of use, and its slopes |
| `tests` | the inputs `at` which each was made, the `measured` value, its `uncertainty`; for a model, the `predicted` value and its `predictedUncertainty` (0 if left out) |
| `from`, `to` | in a test, the least and greatest values its true inputs may have had |
| `low`, `high` | the claim for a quantity: either or both |
| `maxError` | the claim for a model: predicted and real values differ by at most this |
| `highProof`, `lowProof` | the cells, in preorder: `[input, value]` cuts a cell and is followed by the part below and the part above; a number is the test that proves the bound in the cell |
| `groups` | dimensionless groups of the inputs, `{"name", "exponents", "minSlope", "maxSlope"}`; the proofs then cut the groups, and the claim must be on a dimensionless quantity |

**What it proves.** For every quantity `f` that has the assumed slopes and of which the tests are true,
`low ≤ f ≤ high` at every point of the domain (`VerifiedFewTests.le_high`, `low_le`); for every model and
reality whose difference has the assumed slopes, the difference is at most `maxError`
(`VerifiedFewTests.error_le`); the same with groups (`grouped_le_high`, `grouped_low_le`,
`grouped_error_le`).

**What it does not prove**, besides the slopes:

* Anything outside the box of `inputs`. A test may lie outside it; the slopes are then assumed as far as
  the test, and the verdict says so.
* That each true value lies within its `uncertainty`. The uncertainty here is a limit that is never
  exceeded, not a 95 % interval: one wrong test can make the claim wrong.
* That the inputs listed are all that matter. An input left out must not change between the tests and the
  use, or its effect belongs in the uncertainty.
* For a model, that the tests were not used to tune it, and that the program in use is the one that made
  the predictions. If the inputs of a test are uncertain (`from`, `to`), the `predictedUncertainty` must
  also cover how much the prediction changes over that box.
* Jumps: a quantity with a jump (buckling, transition to turbulence, a phase change) has no
  greatest slope there. A trend may still hold across the jump.

**Uncertain inputs and trends.** A trend covers the end of the domain only when the test is surely at the
end or beyond it. Aim beyond the corner by the uncertainty of the settings.

**A statistical bound is another thing.** [`error-rate-bound`](error-rate-bound.md) and
[`conformal-coverage`](conformal-coverage.md) speak about a population: with many items drawn at random,
most new ones are right, with a stated confidence, and no assumption on slopes. They say nothing about one
chosen point, and need tens or thousands of random items. This kind speaks about every point, with no
probability, from a few tests at chosen points, and pays for it with the assumption on slopes.
[`validation-comparison`](validation-comparison.md) speaks about one test point only; its uncertainties can
serve here if they are limits.

**Work.** It grows with the number of cells times the number of inputs, plus the square of the number of
tests (every pair is compared; at most 1000 tests).

The Python functions are `few_tests_certificate`, `few_tests_bounds` (the best bounds that the tests
show), `few_tests_range` (at one point) and `few_tests_plan`. Example:
[`examples/python/few_tests.py`](../../examples/python/few_tests.py), with invented data.

The mathematics is the extension theorem of E. J. McShane, *Extension of range of functions*, Bulletin of
the American Mathematical Society 40 (1934) 837–842
(<https://doi.org/10.1090/S0002-9904-1934-05978-0>).

Schema:
[`schemas/few-tests-validation.schema.json`](../../schemas/few-tests-validation.schema.json);
authoritative definitions: `Englib/Core/Validation/FewTests.lean`,
`Englib/Core/Validation/FewTests/Groups.lean`, `Englib/Cert/Core/Validation/FewTests.lean`.
