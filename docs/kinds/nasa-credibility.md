# Credibility of models and simulations: NASA-STD-7009B assessment levels

| `kind` | Claim |
|---|---|
| `"nasa-credibility"` | every factor of a NASA-STD-7009B capability or results assessment reaches the threshold set by the project |

NASA-STD-7009B, *Standard for Models and Simulations* (NASA Office of the Chief Engineer,
approved 2024-03-05), requires a record of two assessments:

* the **M&S capability**, at the end of development (4.2.1.8, [M&S 48]), five factors: data
  pedigree; verification; validation; development technical review; development
  process/product management;
* the **M&S results**, for a use (4.3.6.1, [M&S 31]), six factors: use assessment; input
  pedigree; uncertainty characterization; results robustness; use/analysis technical review; use
  process/product management.

Each factor is assessed at a level, a discrete step with no partial credit, labelled 0 ("no
supporting information") to 4 ("gold-standard") in Appendix E, an illustrative labelling. The
standard sets no thresholds: the project records them ([M&S 43e]), and the outcome includes the
gap between each assessed level and its threshold (4.3.8). The factors are not to be compared or
combined (Appendix E.2).

The checker accepts the certificate when no factor has a gap, and otherwise lists the gaps.

```json
{ "kind": "nasa-credibility", "rule": "nasa-std-7009b-2024", "assessment": "capability",
  "application": "cardiac EP solver, monodomain",
  "assessed": [2, 3, 2, 2, 2], "thresholds": [2, 2, 2, 2, 2],
  "evidence": [ { "factor": 2, "reference": "valid_cardiac_ep_convergence.json" } ] }
```

**What it does not prove**: the levels are the assessors' judgements against the level
definitions of Appendix E, which the checker cannot see; the evidence listed is checked
separately; a project's own relabelling of the levels is not this rule. The other requirements of
the standard (records, reporting, reviews) are outside the certificate. Transcribed from the
2024 text; not reviewed. The predictive capability maturity model is [`pcmm`](pcmm.md).

Schema: [`schemas/nasa-credibility.schema.json`](../../schemas/nasa-credibility.schema.json);
authoritative definitions: `Englib/Core/Credibility.lean`, `Englib/Cert/Core/Credibility.lean`.
