/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Risk of an accident with several causes: definitions

The definitions of `Englib.Practice.Risk` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib

namespace Risk

section Field

variable {n : Nat}

/-- Chance of the combination `w` (true: the part fails), for failure chances `p`.
Over `Rat`, the model's `chance` (`chanceQ_eq`). -/
def chanceQ (p : Fin n → Rat) (w : Fin n → Bool) : Rat :=
  (List.ofFn fun i => if w i then p i else 1 - p i).prod

end Field

variable {n : Nat}

/-- A study with each cause given as a list of parts: what the checker runs. The model's
`Study` has each cause as a set of parts (`ListStudy.toStudy`). -/
structure ListStudy (n : Nat) where
  /-- Largest chance that each part fails. -/
  part : Fin n → Rat
  /-- Causes of the accident: lists of parts that all fail. -/
  causes : List (List (Fin n))
  /-- Largest allowed chance of the accident. -/
  limit : Rat

namespace ListStudy

variable (c : ListStudy n)

/-- Sum over the causes of the product of the chances of their parts (`Study.bound` when no
part is twice in a cause: `ListStudy.bound_eq`). -/
def bound : Rat := (c.causes.map fun s => (s.map c.part).prod).sum

/-- **Exact check**: chances from 0 to 1, no part twice in a cause, the sum within the limit. -/
def Check : Prop :=
  (∀ i, 0 ≤ c.part i ∧ c.part i ≤ 1) ∧ (∀ s ∈ c.causes, s.Nodup) ∧ c.bound ≤ c.limit

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

end ListStudy

end Risk

end Englib
