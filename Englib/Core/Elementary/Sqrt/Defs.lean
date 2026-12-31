/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Exact bounds of square roots: definitions

The definitions of `Englib.Core.Elementary.Sqrt` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace SqrtBounds

/-- Decimals of the candidates. -/
def digits : Nat := 12

/-- A candidate lower bound of `√q`. -/
def lo (q : Rat) : Rat := (Nat.sqrt (q * 10 ^ (2 * digits)).floor.toNat : Rat) / 10 ^ digits

/-- A candidate upper bound of `√q`. -/
def hi (q : Rat) : Rat :=
  (Nat.sqrt (-(-(q * 10 ^ (2 * digits))).floor).toNat + 1 : Rat) / 10 ^ digits

/-- The bounds `lo ≤ √q ≤ hi` can be proved by squaring. -/
def Box (q l h : Rat) : Prop := 0 ≤ l ∧ l ^ 2 ≤ q ∧ 0 ≤ h ∧ q ≤ h ^ 2

instance (q l h : Rat) : Decidable (Box q l h) := by unfold Box; infer_instance

end SqrtBounds

end Englib

