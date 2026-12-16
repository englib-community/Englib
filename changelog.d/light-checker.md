- The checker no longer needs Lean's compiler or Mathlib to run, kind by kind. A program that uses
  any of Lean's own library starts all of it, which is most of the 110 MB of `englib-check`.
  - `Englib.Run.Json` is a copy of Lean's JSON (value, parser, printer, `FromJson` and
    `ToJson`) that imports only `Init` and `Std`. Every checker now reads certificates with it,
    and gives the same answer and message as before on all 1472 example certificates.
    `Englib.Run.Deriving` gives `deriving FromJson, ToJson` for it, at compile time only.
  - Models split what the checker runs (`Model/Defs.lean`, without Mathlib) from their theorems,
    and checkers move the theorems that need Mathlib to `Checker/Meaning.lean`. Where a model is
    stated over any field or with Mathlib's sums, `Defs` has the same definitions over `Rat`, and
    the model proves them equal. Done for 11 kinds of mechanical engineering: `noise-dose`,
    `betz-limit`, `fit`, `bearing`, `bolts`, `joint-group`, `spring`, `tools`, `vessel`,
    `static-equilibrium` and `shaft-strength`. `Core.Validity` needs no Mathlib any more.
  - `englib-check-light` (`CheckLight.lean`) runs these kinds with the same driver as
    `englib-check` (`Englib.Cert.Driver`, now shared): 4.1 MB stripped (1.1 MB compressed)
    instead of 111 MB, 25 MB of memory, 0.03 s for the 33 example certificates. CI builds it and
    checks that it has no Mathlib code and answers as the full checker
    (`scripts/check_light.py`). `Englib.Cert.Registry.Light` (generated) lists its kinds, and
    `scripts/light.py` says why a module is not light. When every kind is light, it replaces
    `englib-check`.
- `tools`: the number of different tools is now stated with `List.eraseDups` (Lean core) instead
  of Mathlib's `List.dedup`; it is the same number.
- `englib-check-fast` really imports no Mathlib now (its docstring said so; `Cert.Basic` did).
- `englib-check-fast` is 3.1 MB stripped (0.9 MB compressed) instead of 124 MB: `FastCheck.lean`
  is now a module, linked with `--gc-sections`. Both are needed: the main file of a program that
  is not a module starts all of Lean, so the linker keeps its compiler.
