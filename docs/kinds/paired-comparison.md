# Validation: RMS error and correlation of paired values

| `kind` | Claim |
|---|---|
| `"paired-comparison"` | simulated and measured values at the same sites differ by an RMS error of at most `maxRms`, and their Pearson correlation is at least `minCorrelation` |

A simulation is compared with measurements of the same quantity at the same sites: activation
times or action potential durations at the sites of an optical or electrode map, for example.
Pathmanathan and Gray, "Validation and Trustworthiness of Multiscale Models of Cardiac
Electrophysiology", *Front. Physiol.* 9 (2018) 106, Figure 4, show such comparisons; panel (B)
uses the two metrics of this kind, the root mean squared (RMS) error and Pearson's correlation
coefficient. The RMS error measures the difference in the units of the quantity; the
correlation measures how well the pattern is reproduced, whatever a uniform shift or scale.

With `n` pairs `(s, m)`: `RMS = √(Σ (s − m)² / n)` and
`r = (n Σ s m − Σ s Σ m) / √((n Σ s² − (Σ s)²)(n Σ m² − (Σ m)²))`. The checker decides
`RMS ≤ maxRms` and `r ≥ minCorrelation` exactly, the square roots squared out
(`Englib.Paired.rms_le`, `Englib.Paired.le_pearson`), in one pass over the pairs. At least one
of the two requirements is given; `minCorrelation` is in `[0, 1]` and needs two pairs and two
series that are not constant. The report gives both metrics and the bias `Σ (s − m) / n`; a
refusal names the site with the largest difference.

```json
{ "kind": "paired-comparison",
  "pairs": [ {"site": "E00", "simulated": {"num": 5191, "den": 1000},
              "measured": {"num": 3433, "den": 1000}}, ... ],
  "maxRms": {"num": 5, "den": 2}, "minCorrelation": {"num": 19, "den": 20},
  "quantity": "activation time", "units": "ms" }
```

**What it does not prove**: that the simulated and measured values are the same quantity at the
same sites (registration of the model to the measurements, and like-for-like comparison: for
example optical signals are not transmembrane voltages, Pathmanathan and Gray 2018); anything
about the uncertainty of the measurements, which the checker ignores (with an experimental
uncertainty for one value, see [`validation-comparison`](validation-comparison.md)); that the
thresholds are enough for a context of use (they are the user's; Pathmanathan and Gray give
none). A high correlation alone is weak evidence: in `examples/python/cardiac_map_validation.py`
a model with its fibres turned by 90 degrees still has `r ≈ 0.90`, but an RMS error of 30.

Schema: [`schemas/paired-comparison.schema.json`](../../schemas/paired-comparison.schema.json);
authoritative definitions: `Englib/Core/Validation/Paired.lean`,
`Englib/Cert/Core/Validation.lean`.
