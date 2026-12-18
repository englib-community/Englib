# Risk-informed credibility (FDA 2023 guidance)

| `kind` | Claim |
|---|---|
| `"risk-informed-credibility"` | a credibility plan or assessment is consistent with its model risk: the risk follows from the grades, every level below the commensurate one has a rationale, and every assessed level reaches its goal |

The FDA guidance *Assessing the Credibility of Computational Modeling and Simulation in Medical
Device Submissions* (Food and Drug Administration, United States, issued 17 November 2023;
nonbinding recommendations) follows the risk-informed framework of ASME V&V 40:

* **Model risk** (Section VI.A.(3)) combines *model influence* (the weight of the model against
  the other evidence) and *decision consequence* (the significance of an adverse outcome of a
  wrong decision). Figure 2 of the guidance shows a 3 × 3 grid with five levels, low,
  low-medium, medium, medium-high, high; Englib reads it as the sum of the two grades
  (`Englib.Credibility.fda2023Risk`; transcribed from the figure, **not reviewed**). The guidance
  calls it a possible scheme: a certificate may give its own grid in `riskGrid`, which must be
  monotone (more influence or a worse consequence never lowers the risk).
* **Credibility factors** (Step 5): each has a gradation of levels of rigor; the project selects
  a credibility goal, or identifies the level of activities already performed. If the goal, or
  the assessed level, is below the level commensurate with model risk, a rationale is needed
  (Step 5.3).

```json
{ "kind": "risk-informed-credibility", "rule": "fda-2023-cmns-credibility",
  "application": "...", "contextOfUse": "...",
  "modelInfluence": "medium", "decisionConsequence": "low", "modelRisk": "low-medium",
  "factors": [
    { "name": "Numerical code verification", "levels": 4, "commensurate": 3, "goal": 4,
      "assessed": 4, "evidence": ["valid_cardiac_bath_convergence.json"] },
    { "name": "Test samples", "levels": 5, "commensurate": 3, "goal": 2, "rationale": "..." } ] }
```

**What it proves** (`Cert.VerifiedRiskCredibility.risk_eq`, `rationale_of_goal_lt`,
`rationale_of_assessed_lt`, `goal_le_assessed`): the claimed model risk is that of the grid for
the given grades; every goal or assessed level is on its gradation; every one below the
commensurate level has a nonempty rationale; every assessed level reaches its goal.

**What it does not prove**: the grades, gradations, commensurate levels and assessed levels are
the assessors' judgements (the checker trusts them); a rationale is required, not judged; the
evidence listed is checked separately (check each certificate it references, for example
[`cardiac-ep-convergence`](cardiac-ep-convergence.md),
[`cardiac-bath-convergence`](cardiac-bath-convergence.md),
[`guccione-stress`](guccione-stress.md), [`activation-times`](activation-times.md)). A
consistent plan is not an accepted submission. See also [`pcmm`](pcmm.md) and
[`nasa-credibility`](nasa-credibility.md).

**Example**: `examples/python/cardiac_credibility_plan.py`; copies without the rationale of a
factor below its commensurate level, or claiming a low risk, are refused.

Schema: [`schemas/risk-informed-credibility.schema.json`](../../schemas/risk-informed-credibility.schema.json);
authoritative definitions: `Englib/Core/Credibility.lean`, `Englib/Cert/Core/Credibility.lean`.
