/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Fractions around `π`

The two fractions of `Englib.Core.Elementary.Trig` that enclose `π`, without Mathlib, for the
checker; `TrigBounds.piLo_lt` and `TrigBounds.lt_piHi` (there) prove that they do.
-/

@[expose] public section

namespace Englib

namespace TrigBounds

/-- A fraction below `π`: `3.14159265358979323846` (Mathlib `Real.pi_gt_d20`). -/
def piLo : Rat := 314159265358979323846 / 10 ^ 20

/-- A fraction above `π`: `3.14159265358979323847` (Mathlib `Real.pi_lt_d20`). -/
def piHi : Rat := 314159265358979323847 / 10 ^ 20

end TrigBounds

end Englib
