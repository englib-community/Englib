- Citations: code, documentation, schemas, examples and slides cite only works that are freely
  available online (open-access papers, public reports, standards by issuer, edition and
  clause). Methods keep their usual names; each is stated in full in the text. The maturity
  model (`pcmm`) now points to the public Sandia report SAND2007-5948.
- Breaking: the `rule` values of three kinds are renamed to versioned, neutral names, and the
  old values are refused: `grid-convergence` uses `"gci-v1"`, `pcmm` uses `"pcmm-v1"`, and
  `validation-comparison` uses `"validation-rss-v1"` (root-sum-square) or
  `"validation-conservative-v1"`. The rules themselves are unchanged. In Lean,
  `Validation.Comparison.Aggregation.roache2017` is now `.conservative`.
