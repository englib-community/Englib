/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Factorial.Defs
public import Englib.Core.Elementary.Exp.Defs

/-!
# Enough spare parts for a period: definitions

The definitions of `Englib.Practice.Spares` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Spares

/-- `Σ_{k ≤ s} mᵏ / k!`, as a fraction. Over `Rat`, the model's `partialSum` (`partialSumQ_eq`). -/
def partialSumQ (m : Rat) (s : Nat) : Rat :=
  (List.ofFn fun (j : Fin (s + 1)) => (fun k : Nat => m ^ k / fact k) j).sum

/-- A fraction at most `lastChance m s` (for `m ≥ 0`), and never negative.
Over `Rat`, the model's `chanceLo` (`chanceLoQ_eq`). -/
def chanceLoQ (m : Rat) (s : Nat) : Rat := max 0 (ExpBounds.expLoQ (-m) * partialSumQ m s)

/-- **The exact check**: every average `m i` is not negative, and the product of the
`chanceLo` is at least `target`. Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ {n : Nat} (m : Fin n → Rat) (s : Fin n → Nat) (target : Rat) : Prop :=
  (∀ i, 0 ≤ m i) ∧ target ≤ (List.ofFn fun i => chanceLoQ (m i) (s i)).prod

instance {n : Nat} (m : Fin n → Rat) (s : Fin n → Nat) (target : Rat) :
    Decidable (CheckQ m s target) := by
  unfold CheckQ; infer_instance

end Englib.Spares
