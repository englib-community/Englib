# Validation comparison: model error from one experiment

| `kind` | Claim |
|---|---|
| `"validation-comparison"` | the model error of a simulation, compared with one experimental value, is at most a required bound, given the numerical, input and experimental uncertainties |

The validation approach of ASME V&V 20-2009 (*Standard for Verification and Validation in
Computational Fluid Dynamics and Heat Transfer*), as quoted and extended by P. J. Roache,
"Interpretation of Validation Results Following ASME V&V20-2009", *J. Verif. Valid. Uncert.* 2
(2017) 024501:

* the comparison error is `E = S − D`, simulation minus experiment (Eq. (1));
* the model error `δ_model` differs from `E` by the numerical, input and experimental errors
  (V&V 20, Eq. (1-5-7); Roache Eq. (2)); their uncertainties combine into `U_val`:
  `rule = "roache-2017-eq-3"`: `U_val = √(U_num² + U_input² + U_D²)`;
  `rule = "roache-2017-eq-4"`: `U_val = U_num + √(U_input² + U_D²)`, more conservative,
  recommended by Roache;
* `δ_model` probably lies in `E ± U_val` (Eq. (5)), so `|δ_model| ≤ U_val + |E|` (Eq. (9)).

The checker accepts the certificate when `U_val + |E| ≤ maxModelError`, decided exactly (the
square root is squared out; `Englib.Comparison.uVal_le_iff`). The report says which case of
Roache applies: 1A when `|E| ≥ 7 U_val` (Eq. (8), a provisional factor): `E` estimates the
model error; otherwise 2\*: the model error is within the noise of the exercise. When `U_val`
alone exceeds the requirement, the report says so: the exercise is too uncertain to decide,
whatever the model.

`U_num` can come from a [`grid-convergence`](grid-convergence.md) certificate; the result can
be evidence for the validation element of [`pcmm`](pcmm.md) or
[`nasa-credibility`](nasa-credibility.md).

```json
{ "kind": "validation-comparison", "rule": "roache-2017-eq-4",
  "simulation": {"num": 1234, "den": 10}, "data": {"num": 1210, "den": 10},
  "uNum": {"num": 5, "den": 10}, "uInput": {"num": 8, "den": 10}, "uData": {"num": 15, "den": 10},
  "maxModelError": {"num": 5, "den": 1}, "quantity": "wall heat flux", "units": "kW/m2" }
```

**What it does not prove**: that `S` and `D` describe the same quantity at the same conditions,
or that the uncertainties were estimated correctly (the checker trusts the values); "probably"
in Eq. (5) is a statement of the uncertainty analysis, about 95 % with expanded uncertainties.
One set point says nothing about the rest of the domain of validation, nor about an
application outside it. This transcription follows Roache 2017, not the text of ASME V&V
20-2009: not reviewed against the standard.

Schema: [`schemas/validation-comparison.schema.json`](../../schemas/validation-comparison.schema.json);
authoritative definitions: `Englib/Core/Validation/Comparison.lean`,
`Englib/Cert/Core/Validation.lean`.
