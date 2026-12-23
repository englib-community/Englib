- Citations: code, documentation, schemas, examples and slides cite works that are freely
  available online (open-access papers, public reports, standards by issuer, edition and
  clause); a work that is not is still cited where a constant, rule or data set comes from it
  and no public source gives the same values. Methods keep their usual names. New public
  sources: SAND2007-5948 (`pcmm`), AIAA paper 2010-126 (factors of the grid convergence index),
  SAND2020-3788C (validation comparison), LA-UR-24-32687 (Ergun's constants), the report
  IN-1403 on OSTI (containment tests), NRC ADAMS and Regulatory Guide 1.92 (CQC correlation).
- Breaking: the `rule` values of three kinds are renamed to versioned, neutral names, and the
  old values are refused: `grid-convergence` uses `"gci-v1"`, `pcmm` uses `"pcmm-v1"`, and
  `validation-comparison` uses `"validation-rss-v1"` (root-sum-square) or
  `"validation-conservative-v1"`. The rules themselves are unchanged. In Lean,
  `Validation.Comparison.Aggregation.roache2017` is now `.conservative`.
