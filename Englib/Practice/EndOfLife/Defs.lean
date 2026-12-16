/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# End of life: is enough of the product reused or recycled?: definitions

The definitions of `Englib.Practice.EndOfLife` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.EndOfLife

variable {n : Nat}

/-- The total mass of all parts. -/
def total (mass : Fin n → Rat) : Rat := ((List.finRange n).map mass).sum

/-- The mass of the parts that count (`counts i`). -/
def counted (mass : Fin n → Rat) (counts : Fin n → Bool) : Rat :=
  ((List.finRange n).map fun i => if counts i then mass i else 0).sum

/-- The mass of the parts that count, out of the total. -/
def share (mass : Fin n → Rat) (counts : Fin n → Bool) : Rat :=
  counted mass counts / total mass

/-- **The exact check**: masses are not negative, the total is positive, and the mass that
counts is at least `target` times the total. -/
def Check (mass : Fin n → Rat) (counts : Fin n → Bool) (target : Rat) : Prop :=
  (∀ i ∈ List.finRange n, 0 ≤ mass i) ∧ 0 < total mass ∧
    target * total mass ≤ counted mass counts

/-- The check, decided by a plain loop (fast on long lists). -/
instance (mass : Fin n → Rat) (counts : Fin n → Bool) (target : Rat) :
    Decidable (Check mass counts target) :=
  decidable_of_iff ((List.finRange n).all (fun i => decide (0 ≤ mass i)) = true ∧
      0 < total mass ∧ target * total mass ≤ counted mass counts)
    (by simp only [Check, List.all_eq_true, decide_eq_true_eq])

end Englib.EndOfLife
