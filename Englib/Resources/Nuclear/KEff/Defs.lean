/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Proved bounds of the effective multiplication factor: definitions

The definitions of `Englib.Resources.Nuclear.KEff` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- The importance `w` seen by unknown `j` through the operator `A`: `(wᵀ A)_j`, with `n`
unknowns. Over `Rat`, the model's `weighted` (`weightedQ_eq`); written by hand. -/
def weightedQ {n : Nat} (w : Fin n → Rat) (A : Fin n → Fin n → Rat) (j : Fin n) : Rat :=
  (List.ofFn fun i => w i * A i j).sum

/-- **Certificate**: `lo wᵀM ≤ wᵀF ≤ hi wᵀM` and `wᵀM > 0`, entry by entry. Over `Rat`, the
model's `ImportanceBound` (`ImportanceBoundQ_eq`); written by hand. -/
def ImportanceBoundQ {n : Nat} (M F : Fin n → Fin n → Rat) (w : Fin n → Rat) (lo hi : Rat) :
    Prop :=
  ∀ j, 0 < weightedQ w M j ∧ lo * weightedQ w M j ≤ weightedQ w F j ∧
    weightedQ w F j ≤ hi * weightedQ w M j

instance {n : Nat} (M F : Fin n → Fin n → Rat) (w : Fin n → Rat) (lo hi : Rat) :
    Decidable (ImportanceBoundQ M F w lo hi) := by
  unfold ImportanceBoundQ; infer_instance

end Nuclear

end Englib
