/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: one prediction with its errors

Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`. The whole kind is
tested by the certificates `heated_plate*`.
-/

open Englib Englib.Prediction

/-- A load with reference 2 and a coefficient with reference 4. -/
def twoInputs : Fin 2 → Input := ![⟨.load, 2⟩, ⟨.coefficient, 4⟩]

/-- The load from 1 to 4, the coefficient from 2 to 8. -/
def twoRanges : Fin 2 → ℚ × ℚ := ![(1, 4), (2, 8)]

-- The factors go from (1/2)(4/8) to (4/2)(4/2).
#guard factors twoInputs twoRanges == (1 / 4, 4)
#guard boxOk twoInputs twoRanges

-- A positive answer, a negative one, and one of unknown sign: always the outer ends.
#guard modelIn twoInputs 1 (10, 12) twoRanges == (5 / 2, 48)
#guard modelIn twoInputs 1 (-12, -10) twoRanges == (-48, -5 / 2)
#guard modelIn twoInputs 1 (-1, 1) twoRanges == (-4, 4)
-- A negative scale turns the range around.
#guard modelIn twoInputs (-1) (10, 12) twoRanges == (-48, -5 / 2)

-- The error of the model is added on both sides; a limit that is reached exactly is met.
#guard meets (5, 10) 2 (some 3) (some 12)
#guard !meets (5, 10) 2 (some 3) (some 11)
#guard !meets (5, 10) 2 (some 4) none

-- An input of 0 has no factor as a coefficient: refused.
#guard !boxOk twoInputs ![(1, 4), (0, 8)]
