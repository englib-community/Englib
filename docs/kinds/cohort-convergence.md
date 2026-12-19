# Solution verification over a cohort: the mesh is fine enough for every case

| `kind` | Claim |
|---|---|
| `"cohort-convergence"` | on the chosen mesh, the discretization error of every case of a cohort, against its finest mesh, is at most a bound |

A mesh resolution study done on one case says little about the next. Galappaththige et al.,
"Credibility assessment of patient-specific computational modeling using patient-specific
cardiac modeling as an exemplar", *PLOS Comput. Biol.* 18 (2022) e1010541, Section 3.1, ran
four meshes for each of 24 patient-specific ventricular models and found the error on the medium
mesh to vary widely across patients, with one outlier: "a single-patient mesh resolution study
could lead to an erroneous conclusion regarding appropriate step-sizes for other patients".
They measured each patient's error against its finest mesh, for a scalar (a normalised
activation time) and a signal (the ECG, by the scaled infinity norm `‖φ_X − φ_H‖∞ / ‖φ_H‖∞`),
and summarised the cohort by the coefficient of variation of the errors (their Table 4).

The certificate gives, for every case, its result on every mesh, coarse to fine, the last the
reference; a result is a list of samples (one for a scalar). With `"error": "absolute"` the
error of a case is `max |v − r|`, with `"relative"` it is `max |v − r| / max |r|`. The checker
accepts the certificate when the error of **every** case on `mesh` is at most `maxError`, and,
with `maxCov`, when the coefficient of variation of the errors (sample standard deviation over
mean) is at most `maxCov`, decided exactly (`Englib.Verification.Cohort`). The report gives,
mesh by mesh, the largest error, its case and the coefficient of variation, and the coarsest
mesh accepted by the first case alone next to the one accepted by the cohort. A refusal names
the worst case, and says when a single-case study would have accepted the mesh.

```json
{ "kind": "cohort-convergence", "meshes": ["0.5 mm", "0.25 mm", "0.125 mm"],
  "mesh": "0.25 mm", "error": "absolute", "maxError": {"num": 1, "den": 10},
  "cases": [ {"name": "case 1", "results": [[{...}], [{...}], [{...}]]}, ... ],
  "quantity": "activation time of the far corner per mm", "units": "time units/mm" }
```

**What it does not prove**: that the reference is converged (errors are against the finest
mesh, not the exact solution: a [`grid-convergence`](grid-convergence.md) certificate per case
can say more); that a case outside the cohort behaves alike; anything about time lags between
signals (Galappaththige et al. also estimated the lag of the ECGs, not done here). The paper does
not say which divisor its coefficient of variation uses; here it is `n − 1`.

Schema: [`schemas/cohort-convergence.schema.json`](../../schemas/cohort-convergence.schema.json);
authoritative definitions: `Englib/Core/Verification/Cohort.lean`,
`Englib/Cert/Core/Verification/Cohort.lean`.
