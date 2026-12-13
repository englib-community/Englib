/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Basic

/-!
# Faults that spread, and the barriers that stop them

A fault in one part can cause a fault in another: a short circuit overheats a cable, a burst
pipe floods a room, a crashed program stops the next one. Draw an arrow from each part to the
parts its fault can affect. Some parts are *barriers*: a fault reaching them goes no further
(a fuse, a fire wall, a watchdog). Some parts are *hazards*: a fault must never reach them.

## Main definitions

* `FaultSpread.Net n`: `n` parts, the arrows, where faults start, barriers and hazards.
* `FaultSpread.Net.Reach`: the parts a fault can reach from where faults start.
* `FaultSpread.Net.Closed S`: a set of parts that holds where faults start and is closed
  along the arrows out of parts that are not barriers.

## Main statements

* `FaultSpread.Net.reach_mem`: every part a fault can reach is in any closed set.
* `FaultSpread.Net.no_hazard`: **if a closed set holds no hazard, no fault reaches a hazard.**

## Implementation notes

A closed set is a certificate: the checker builds the set of reachable parts, then checks in
one pass over the arrows that it is closed. The arrows say what *can* happen; they are a model
the designer gives, and a missing arrow is a missing way for faults to spread.

## Tags

fault propagation, containment, barrier, defence in depth, hazard

## Summary

- Contents: faults that spread, and the barriers that stop them
- Results: **a closed set with no hazard: no fault reaches a hazard**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.FaultSpread

/-- A network of `n` parts. -/
structure Net (n : ℕ) where
  /-- The arrows: a fault in the first part can cause a fault in the second. -/
  arrows : List (Fin n × Fin n)
  /-- Parts where faults start. -/
  source : Fin n → Bool
  /-- Parts that stop a fault. -/
  barrier : Fin n → Bool
  /-- Parts a fault must not reach. -/
  hazard : Fin n → Bool

namespace Net

variable {n : ℕ} (N : Net n)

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

/-- **Every part a fault can reach is in any closed set.** -/
theorem reach_mem {S : Fin n → Bool} (hS : N.Closed S) {i : Fin n} (h : N.Reach i) :
    S i = true := by
  induction h with
  | start hs => exact hS.1 _ hs
  | spread _ hb ha ih => exact hS.2 _ ha ih hb

/-- **If a closed set holds no hazard, no fault reaches a hazard.** -/
theorem no_hazard {S : Fin n → Bool} (h : N.Check S) {i : Fin n} (hi : N.hazard i = true) :
    ¬ N.Reach i := fun hr => by
  have := reach_mem h.1 hr
  rw [h.2 i hi] at this
  exact Bool.false_ne_true this

end Net

end Englib.FaultSpread
