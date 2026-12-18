/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Stacking boxes: definitions

The definitions of `Englib.Manufacturing.Packaging` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401411`
-/

@[expose] public section

namespace Englib

namespace Packaging

/-- Load on the bottom box of `n` boxes of weight `w`. -/
def bottomLoad (n : Nat) (w : Rat) : Rat := ((n : Rat) - 1) * w

/-- Highest stack, `1 + ⌊bct / (s w)⌋`, as core Lean computes it. Over `Rat`, the model's
`maxStack` (`maxStackQ_eq`); written by hand. -/
def maxStackQ (bct s w : Rat) : Nat := (bct / (s * w)).floor.toNat + 1

end Packaging

end Englib

