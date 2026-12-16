/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Tyre size and speedometer error: definitions

The definitions of `Englib.Automotive.Tyre` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400299`
-/

@[expose] public section

namespace Englib

namespace Tyre

/-- True speed when the speedometer, calibrated for the diameter `D`, shows `v` on a tyre of
diameter `D'`. Over `Rat`, the model's `trueSpeed` (`trueSpeedQ_eq`). -/
def trueSpeedQ (v D D' : Rat) : Rat := v * D' / D

end Tyre

namespace Tyre

/-- Millimetres per inch: exactly 25.4 (international yard and pound agreement, 1959). -/
def inchMM : Rat := 254 / 10

/-- Diameter (mm) of a tyre marked `w/a Rr`: width `w` (mm), aspect ratio `a` (%), rim `r`
(inches). -/
def diameter (w a r : Rat) : Rat := r * inchMM + 2 * w * a / 100

end Tyre

end Englib
