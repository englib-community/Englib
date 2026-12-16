- 245 kinds of 405 now check without Mathlib (`englib-check-light`: 8.4 MB stripped, 1.9 MB
  compressed, the same answers as `englib-check` on 598 example certificates). 50 `Core` modules
  are split like models; the bounds of `exp` have copies over `Rat` with a factorial of their own
  (`ExpBounds.fact`, `fact_eq`). `scripts/lightify.py` now also copies definitions over `ℚ` that
  use `∑`, `∏` or `|x|`, drops imports of models over `ℝ` that only theorems use, and restates
  fields stated with copies in `Meaning` proofs; `scripts/wrap_lean.py` wraps long lines.
