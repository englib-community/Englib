# Validation comparison: model error from one experiment

| `kind` | Claim |
|---|---|
| `"validation-comparison"` | the model error of a simulation, compared with one experimental value, is at most a required bound, given the numerical, input and experimental uncertainties |

The validation approach of ASME V&V 20-2009 (*Standard for Verification and Validation in
Computational Fluid Dynamics and Heat Transfer*), with the formulas as Englib uses them:

* the comparison error is `E = S − D`, simulation minus experiment;
* the model error `δ_model` differs from `E` by the numerical, input and experimental errors;
  their uncertainties combine into `U_val`:
  `rule = "validation-rss-v1"`: `U_val = √(U_num² + U_input² + U_D²)`;
  `rule = "validation-conservative-v1"`: `U_val = U_num + √(U_input² + U_D²)`, more conservative,
  for when the distribution of the numerical error is more like a shifted Gaussian;
* `δ_model` probably lies in `E ± U_val`, so `|δ_model| ≤ U_val + |E|`.

The checker accepts the certificate when `U_val + |E| ≤ maxModelError`, decided exactly (the
square root is squared out; `Englib.Comparison.uVal_le_iff`). The report says which case
applies: 1A when `|E| ≥ 7 U_val` (a provisional factor): `E` estimates the model error;
otherwise 2\*: the model error is within the noise of the exercise. When `U_val` alone exceeds
the requirement, the report says so: the exercise is too uncertain to decide, whatever the model.

`U_num` can come from a [`grid-convergence`](grid-convergence.md) certificate; the result can
be evidence for the validation element of [`pcmm`](pcmm.md) or
[`nasa-credibility`](nasa-credibility.md).

```json
{ "kind": "validation-comparison", "rule": "validation-conservative-v1",
  "simulation": 123.4, "data": 121,
  "uNum": 0.5, "uInput": 0.8, "uData": 1.5,
  "maxModelError": 5, "quantity": "wall heat flux", "units": "kW/m2" }
```

**What it does not prove**: that `S` and `D` describe the same quantity at the same conditions,
or that the uncertainties were estimated correctly (the checker trusts the values); "probably"
is a statement of the uncertainty analysis, about 95 % with expanded uncertainties.
One set point says nothing about the rest of the domain of validation, nor about an
application outside it. The formulas are stated as Englib uses them;
they were not transcribed from the text of ASME V&V 20-2009 and are not reviewed against it.

Sources: the conservative aggregation is in P. J. Roache's public workshop slides (University
of Notre Dame, 2011, slides 5–6); the factor `7` and the cases 1A and 2\* are from P. J.
Roache, "Interpretation of validation results following ASME V&V20-2009", J. Verif. Valid.
Uncert. Quantif. 2 (2017) 024501; the factor `7` is restated in the public paper of Eça,
Dowding and Roache, VVS2020-13077 (Sandia report SAND2020-3788C, page 5).

Schema: [`schemas/validation-comparison.schema.json`](../../schemas/validation-comparison.schema.json);
authoritative definitions: `Englib/Core/Validation/Comparison.lean`,
`Englib/Cert/Core/Validation.lean`.
