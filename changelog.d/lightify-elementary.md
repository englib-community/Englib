- Light checker: 247 kinds of 405 now run without Mathlib.
  - `log` and the trigonometric bounds of `Core.Elementary` have versions over `Rat` without
    Mathlib, proved equal to the model's. The integer logarithms in base 2 are
    `natLog2` and `natClog2`.
  - New `Core.Elementary.Factorial` (`Englib.fact`, equal to `Nat.factorial`) and
    `Core.Elementary.Round` (`Englib.roundQ`, equal to `round`). `exp` uses `Englib.fact`.
  - `scripts/lightify.py` translates factorials and `round`. It also copies the definitions
    and instances that use a copied one, and splits the imported checkers first. A module that
    cannot be split is replaced in imports by the light modules below it.
