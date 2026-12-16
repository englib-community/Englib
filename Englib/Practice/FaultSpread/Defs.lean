/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Faults that spread, and the barriers that stop them: definitions

The definitions of `Englib.Practice.FaultSpread` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.FaultSpread

/-- A network of `n` parts. -/
structure Net (n : Nat) where
  /-- The arrows: a fault in the first part can cause a fault in the second. -/
  arrows : List (Fin n × Fin n)
  /-- Parts where faults start. -/
  source : Fin n → Bool
  /-- Parts that stop a fault. -/
  barrier : Fin n → Bool
  /-- Parts a fault must not reach. -/
  hazard : Fin n → Bool

namespace Net

variable {n : Nat} (N : Net n)

/-- The parts a fault can reach: where faults start, then along arrows out of parts that are not
barriers. -/
inductive Reach : Fin n → Prop
  /-- A fault starts here. -/
  | start {i : Fin n} : N.source i = true → Reach i
  /-- A fault spreads along an arrow out of a part that is not a barrier. -/
  | spread {i j : Fin n} : Reach i → N.barrier i = false → (i, j) ∈ N.arrows → Reach j

/-- A set of parts that holds where faults start and is closed along the arrows out of parts that
are not barriers. -/
def Closed (S : Fin n → Bool) : Prop :=
  (∀ i, N.source i = true → S i = true) ∧
    ∀ a ∈ N.arrows, S a.1 = true → N.barrier a.1 = false → S a.2 = true

instance (S : Fin n → Bool) : Decidable (N.Closed S) := by unfold Closed; infer_instance

/-- **The exact check**: `S` is closed and holds no hazard. -/
def Check (S : Fin n → Bool) : Prop := N.Closed S ∧ ∀ i, N.hazard i = true → S i = false

instance (S : Fin n → Bool) : Decidable (N.Check S) := by unfold Check; infer_instance

variable {N}

end Net

end Englib.FaultSpread
