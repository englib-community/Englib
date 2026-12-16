/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# How far a floor joist can span: definitions

The definitions of `Englib.Civil.Timber.Joist` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400511`
-/

@[expose] public section

namespace Englib

namespace Joist

/-- Midspan deflection (m): load `w` (N/m), span `L` (m), modulus `E` (Pa), second moment `I` (m⁴).
 Over `Rat`, the model's `deflection` (`deflectionQ_eq`). -/
def deflectionQ (w L E I : Rat) : Rat := 5 * w * L ^ 4 / (384 * E * I)

/-- Cube of the longest span for a limit `L / n`.
Over `Rat`, the model's `maxSpanCube` (`maxSpanCubeQ_eq`). -/
def maxSpanCubeQ (w E I n : Rat) : Rat := 384 * E * I / (5 * w * n)

end Joist

end Englib
