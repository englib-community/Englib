/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Availability: the share of the time a system works: definitions

The definitions of `Englib.Practice.Availability` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Availability

/-- **Availability of one part**: `MTBF / (MTBF + MTTR)`. -/
def unit (mtbf mttr : Rat) : Rat := mtbf / (mtbf + mttr)

/-- **Availability of a group** of `c` copies of availability `a`, needing one: `1 − (1 − a)ᶜ`. -/
def group (a : Rat) (c : Nat) : Rat := 1 - (1 - a) ^ c

end Englib.Availability

namespace Englib.Availability

/-- **Availability of a chain of groups** that must all work.
Over `Rat`, the model's `system` (`systemQ_eq`). -/
def systemQ {n : Nat} (a : Fin n → Rat) (c : Fin n → Nat) : Rat :=
  (List.ofFn fun i => group (a i) (c i)).prod

/-- **The exact check**: every part has `MTBF > 0` and `MTTR ≥ 0`, and the system's
availability is at least `target`. Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ {n : Nat} (mtbf mttr : Fin n → Rat) (c : Fin n → Nat) (target : Rat) : Prop :=
  (∀ i, 0 < mtbf i ∧ 0 ≤ mttr i) ∧ target ≤ systemQ (fun i => unit (mtbf i) (mttr i)) c

instance {n : Nat} (mtbf mttr : Fin n → Rat) (c : Fin n → Nat) (target : Rat) :
    Decidable (CheckQ mtbf mttr c target) := by
  unfold CheckQ; infer_instance

end Englib.Availability
