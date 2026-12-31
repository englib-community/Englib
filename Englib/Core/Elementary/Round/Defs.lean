/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Rounding to the nearest integer without Mathlib

For checkers that run without Mathlib. `Englib.roundQ_eq` (in `Englib.Core.Elementary.Round`)
proves it is Mathlib's `round` on `ℚ`.
-/

@[expose] public section

namespace Englib

/-- `x` rounded to the nearest integer, halves up: `⌊x + 1/2⌋` (Mathlib's `round`:
`roundQ_eq`). -/
def roundQ (x : Rat) : Int := (x + 1 / 2).floor

end Englib
