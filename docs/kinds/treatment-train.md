# Treatment train certificates

| `kind` | Claim |
|---|---|
| `"treatment-train"` | stages of treatment in series remove at least a share of a contaminant |

Stages in series each let through a share `1 − ηᵢ` of what reaches them, so the train removes `1 − ∏
(1 − ηᵢ)` (`Englib.Chemical.WaterTreatment`, `Treatment.removal`). The check is exact; the theorem
also bounds the claim by the sum of the stage removals, and a refusal says how much passes. Units:
fractions.

**What it does not prove**: stages acting independently, each removal measured on the water it
receives. The removal or log credit each stage may claim, and the removal required, come from the
rules that apply.

Schema: [`schemas/treatment-train.schema.json`](../../schemas/treatment-train.schema.json);
authoritative definitions: `Englib/Chemical/WaterTreatment.lean`,
`Englib/Cert/Chemical/TreatmentTrain.lean`.
