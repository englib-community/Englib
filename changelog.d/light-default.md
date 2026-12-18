- `englib-check` is now the light program: one native program of a few MB (no Mathlib, no Lean
  compiler) for every kind, in the release archives, the `englib-check` wheels on PyPI and the
  container image. It replaces both `englib-check-light` and `englib-check-fast`, which are gone
  (`CheckLight.lean`, `FastCheck.lean`, `Englib.Cert.Registry.Light`); `sparse-system` runs as
  fast as with `englib-check-fast`. Building it compiles only the code the checker runs, so no
  Mathlib cache is needed (`lake build englib-check`, a few minutes).
- `requirements` and certificates without `kind` (`truss-equilibrium`) are now light too:
  `Englib.Practice.Requirements` imports no Mathlib (its proofs only needed core Lean).
- The GitHub Action builds only the native checker instead of all of Englib, and runs it.
- `CheckCert.lean` is a module (`public def main`, and a `meta import` of `Englib.Cert.Check`
  so that `scripts/englib-check` still runs it in the interpreter).
- `scripts/check_layers.py` requires `Englib.Cert.Registry` and `Englib.Cert.Check` to be light,
  so a checker that imports Mathlib fails CI; `scripts/check_light.py` checks `englib-check`
  against the interpreter on every example certificate.
