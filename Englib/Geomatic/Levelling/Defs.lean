/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Closing a levelling loop: definitions

The definitions of `Englib.Geomatic.Levelling` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401306`
-/

@[expose] public section

namespace Englib

namespace Levelling

variable {n : Nat}

/-- Sum of the measured height steps `d` around a loop: zero if there were no errors.
Over `Rat`, the model's `misclosure` (`misclosureQ_eq`). -/
def misclosureQ (d : Fin n → Rat) : Rat := (List.ofFn fun i => d i).sum

/-- Step `i` corrected in proportion to the length `l i` of its leg.
Over `Rat`, the model's `adjusted` (`adjustedQ_eq`). -/
def adjustedQ (d l : Fin n → Rat) (i : Fin n) : Rat :=
  d i - misclosureQ d * l i / (List.ofFn fun j => l j).sum

end Levelling

end Englib
