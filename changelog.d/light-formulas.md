- Light checker: formulas without Mathlib.
  - The formula layer runs without Mathlib: `Core.Formula`, its slopes, mean-value and pinning
    checks, the one- and two-input tables and curve tables, and case tables have `Defs` with
    copies over `Rat`, each proved equal to the model's (`encloseQ_eq`, `slopeQ_eq`,
    `checkPinnedQ_eq`, `partitionOkQ_eq`, …).
  - `robust`, `formula-cases`, `measurement-uncertainty`, the design-code checks,
    `equation-root`, the systems of equations (`Core.Equations.Krawczyk`), and the air quality
    and drinking water checks run without Mathlib. Their theorems about verified certificates
    are in `Meaning`.
  - New `Core.ListChain`: `isChainB`, a test that neighbours in a list are related, proved to be
    Mathlib's `List.IsChain` (`isChainB_iff`).
  - `scripts/lightify.py --resplit MOD…` splits a model again (after the models it imports got
    copies). It follows the copies of imported models, proves recursive copies by induction,
    uses copies written by hand (`xQ` with `xQ_eq`, marked "written by hand"), renames calls by
    dot notation and named instances, keeps in the model a structure whose statement would
    change, and treats any warning as a failure.
