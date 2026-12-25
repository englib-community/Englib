- `capacity-design`: the columnar form `demandMatrix`, `constraintMatrix` and
  `multiplierMatrix` (one column per fuse or constraint), so that large designs can keep their
  matrices in array files (Python: `capacity_design_certificate(..., columns=True)`, then
  `with_array_files`). The doc page states that a part without multipliers is bounded by the
  fuses' ranges alone.
- `englib-check --json`: a refused certificate has `"outcome"`: `"not-proved"` when its evidence
  (for example the multipliers of `capacity-design`) does not prove its claim but better evidence
  may, `"refused"` otherwise. Python: `CheckResult.outcome`.
