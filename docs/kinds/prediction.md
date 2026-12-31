# Prediction certificates

| `kind` | Claim |
|---|---|
| `"prediction"` | a real quantity predicted by a simulation is within its limits for all inputs in their ranges, with the numerical error, the inputs and the error of the model all counted |

A simulation is wrong for three reasons. The program does not solve its equations exactly (*numerical* error).
The loads and properties are not known exactly (*inputs*). The equations are not reality
(*model-form* error). Usually each is studied in a different report. A `prediction` certificate holds all
three and gives one verdict on the real quantity.

- `numerical`: a complete [`tri-error`](tri-error.md) certificate with a `goal`. It proves a range for the exact answer
  of the equations, for one value of each input.
- `inputs`: for each input, its `name`, its `role`, the `reference` value used in `numerical`, and its range in
  use, `low` to `high` (all above 0). With the role `"load"` the whole load is proportional to it; with
  `"coefficient"`, the whole coefficient `a` is.
- `modelForm`: a complete [`few-tests-validation`](few-tests-validation.md) certificate with `maxError`, on the same
  inputs in the same order. It bounds the error of the model on a domain, from a few tests.
- `low`, `high`: the limits of the real quantity (at least one).
- `scale` (optional, default 1): the quantity predicted is this times the `goal`.

**The parts cannot be quoted wrongly.** They are inside the certificate, checked again, and the bounds are read
from the checked parts. The checker also computes the model at the inputs of each test, and refuses a `predicted`
value that is not the one of this same model. The ranges in use must lie inside the domain of the
tests: nothing is extrapolated.

**What it proves** (`Cert.VerifiedPrediction.within`): for all inputs in their ranges, the real quantity is within the
limits. The equations are linear, so their exact answer is the one at the reference inputs times `load / reference` for each
load and `reference / coefficient` for each coefficient; this is proved, not assumed
(`Cert.VerifiedPrediction.answer_scale`). The three errors are added, not combined as a root of squares: nothing is
assumed about their distributions.

**What it does not prove**, listed under "evidence still needed":
- that the mesh, the load and the fixed sides are those of the real part, and that the goal is what was measured;
- that the error of the model changes with the inputs as slowly as `modelForm` assumes: tests can contradict this, never prove it;
- that each measured value is within its uncertainty of the real one, and that the tests were not used to tune the model;
- that the equations have a solution (the claim is about every solution, as for `tri-error`).

**Limits of this version.** Steady problems in the plane with `c = 0` and the value 0 on the fixed sides (a temperature *rise*, for
example). Inputs that scale the whole load or the whole coefficient. No dimensionless groups in `modelForm`.

**Report.** On a pass: the range of the exact model at the reference inputs and over their ranges, the range of the real
quantity, and the width that each part adds. On a fail: the range that is proved, and what to improve first:
`the real quantity may be from 35.486813 to 74.408216; it must be at most 70. Fix: narrow the ranges of the inputs: they
take the most room`.

Example: [`heated_plate.py`](../../examples/python/heated_plate.py) starts from the result file of a finite element
program. In Python, `vtu_triangles` reads a VTK file (`.vtu`), and `prediction_certificate` joins the parts.

Schema: [`schemas/prediction.schema.json`](../../schemas/prediction.schema.json); definitions:
`Englib/Core/Validation/Prediction.lean`, `Englib/Core/FiniteElement/TriScale.lean`,
`Englib/Cert/Core/Validation/Prediction.lean`.
