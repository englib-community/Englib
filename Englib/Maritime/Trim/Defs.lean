/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Trim of a ship: definitions

The definitions of `Englib.Maritime.Trim` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401502`
-/

@[expose] public section

namespace Englib

namespace Trim

/-- Trim change `∑ wᵢ dᵢ / MCT` (cm): weights `w` (t), levers `d` (m), `mct` (t·m per cm).
Over `Rat`, the model's `change` (`changeQ_eq`). -/
def changeQ {n : Nat} (w d : Fin n → Rat) (mct : Rat) : Rat :=
  ((List.ofFn fun i => w i * d i).sum) / mct

end Trim

end Englib
