/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Combining the peaks of modal responses (SRSS, CQC), with exact bounds: definitions

The definitions of `Englib.Core.Modes.Combination` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ModalCombination

/-- The scale of the rational bounds of `√β`: `√β` is bracketed within `1 / (den β · scale)`. -/
def sqrtScale : Nat := 10 ^ 12

/-- The denominator to which the bounds of `ρ` are rounded outward. -/
def rhoDenominator : Nat := 10 ^ 12

/-- A rational lower bound of `√β`, and an upper one (`Nat.sqrt` of `β` scaled).
Over `Rat`, the model's `sqrtBounds` (`sqrtBoundsQ_eq`). -/
def sqrtBoundsQ (β : Rat) : Rat × Rat :=
  let b := β.den * sqrtScale
  let m := Nat.sqrt (β.num.toNat * β.den * sqrtScale ^ 2)
  ((m : Rat) / b, ((m + 1 : Nat) : Rat) / b)

end ModalCombination

end Englib

