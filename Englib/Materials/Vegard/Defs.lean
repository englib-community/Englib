/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Alloys of compound semiconductors (Vegard's law): definitions

The definitions of `Englib.Materials.Vegard` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401603`
-/

@[expose] public section

namespace Englib

namespace Vegard

/-- Lattice constant at the composition `x`. Over `Rat`, the model's `lattice` (`latticeQ_eq`). -/
def latticeQ (aA aB x : Rat) : Rat := (1 - x) * aA + x * aB

/-- Composition for a target `a`. Over `Rat`, the model's `matching` (`matchingQ_eq`). -/
def matchingQ (aA aB a : Rat) : Rat := (a - aA) / (aB - aA)

end Vegard

end Englib
