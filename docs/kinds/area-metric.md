# Validation: area metric

| `kind` | Claim |
|---|---|
| `"area-metric"` | the area between the distributions of a model's predictions and of measured data is at most a required value |

Model validation compares predictions with experiments. The area metric of Oberkampf and Roy
(*Verification and Validation in Scientific Computing*, Cambridge University Press, 2010,
Section 12.8.2.2, Eq. (12.52)) is the area between the cumulative distribution `F` of the model's
samples (simulations with uncertain inputs) and the empirical distribution `Sₙ` of the
measurements:

`d(F, Sₙ) = ∫ |F(x) − Sₙ(x)| dx`.

It has the units of the quantity, compares whole distributions, and has no sign: a model that is
too high and one that is too low are both penalised. With a single simulation and a single
measurement it is their absolute difference. When each model sample is an interval
(`modelHigh`), the prediction is a probability box and the metric is the area outside it
(Section 12.8.5): zero when the data lie inside.

The checker computes the area exactly, as a sum over the pieces between sample values, and
**the sum is proved equal to the integral** (`Englib.AreaMetric.areaMetric_eq`). The claim is
that it is at most `maxArea`, the user's requirement for the intended use.

```json
{ "kind": "area-metric",
  "model": [ {"num": 101, "den": 1}, {"num": 104, "den": 1}, {"num": 98, "den": 1} ],
  "data": [ {"num": 99, "den": 1}, {"num": 103, "den": 1} ],
  "maxArea": {"num": 3, "den": 1}, "quantity": "peak pressure", "units": "kPa" }
```

**What it does not prove**: that the samples describe the same quantity in the same conditions,
that the measurements are right, or that the required area is adequate for the intended use
(Oberkampf and Roy 2010, Chapter 13); with few samples the area is itself uncertain. A small
area is evidence about the conditions tested, not beyond them.

Schema: [`schemas/area-metric.schema.json`](../../schemas/area-metric.schema.json);
authoritative definitions: `Englib/Core/Validation/AreaMetric.lean`,
`Englib/Cert/Core/Validation.lean`.
