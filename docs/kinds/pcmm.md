# Simulation maturity: predictive capability maturity model

| `kind` | Claim |
|---|---|
| `"pcmm"` | every element of a simulation effort is assessed at or above the maturity its project requires |

The predictive capability maturity model (PCMM) of Oberkampf, Trucano and Pilch (Sandia report
SAND2007-5948, 2007), as presented by Oberkampf and Roy (*Verification and Validation in
Scientific Computing*, Cambridge University Press, 2010, Section 15.2), scores six elements of a
simulation effort for an application, from maturity level 0 to 3 in tenths:

1. representation and geometric fidelity;
2. physics and material model fidelity;
3. code verification;
4. solution verification;
5. model validation;
6. uncertainty quantification and sensitivity analysis.

The project sets the required maturity of each element for the intended use (Section 15.3.1).
The checker colours each element as in Table 15.4 (green: meets the requirement; yellow: short
by one level or less; pink: two or less; red: three or less) and accepts the certificate when
all are green. It never averages the elements: Eq. (15.1), the triple `[min, mean, max]`
(`Englib.Credibility.triple`), is for aggregating several assessments.

Each score can cite its evidence, for example other Englib certificates:
[`order-of-accuracy`](order-of-accuracy.md) or
[`cardiac-ep-convergence`](cardiac-ep-convergence.md) for code verification,
[`grid-convergence`](grid-convergence.md) for solution verification,
[`area-metric`](area-metric.md) or [`validation-comparison`](validation-comparison.md) for model
validation.

```json
{ "kind": "pcmm", "rule": "oberkampf-roy-2010-section-15.2",
  "application": "activation times of a left ventricle model",
  "assessed": [ ... six scores ... ], "required": [ ... six scores ... ],
  "evidence": [ { "element": 3, "reference": "valid_cardiac_ep_convergence.json" } ] }
```

**What it does not prove**: the scores are judgements of the assessors against the descriptors
of Table 15.3, which the checker cannot see; the evidence listed is checked separately; maturity
of the process is not accuracy of the predictions (Section 15.2.2). Related frameworks with
other scales, such as ASME V&V 40, are not this rule; NASA-STD-7009B is
[`nasa-credibility`](nasa-credibility.md).

Schema: [`schemas/pcmm.schema.json`](../../schemas/pcmm.schema.json);
authoritative definitions: `Englib/Core/Credibility.lean`, `Englib/Cert/Core/Credibility.lean`.
