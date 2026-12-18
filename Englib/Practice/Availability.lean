/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.Availability.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Availability: the share of the time a system works

A part works for a while, fails, and is repaired. On average it works `MTBF` (mean time between
failures) and is down `MTTR` (mean time to repair); it works a share `MTBF / (MTBF + MTTR)` of
the time, its *availability*.

A system is a chain of groups that must all work. A group has one or more identical copies and
works while at least one copy works (redundancy). With copies failing and being repaired
independently, a group of `c` copies of availability `a` works a share `1 − (1 − a)ᶜ` of the
time, and the chain the product of its groups' shares.

## Main definitions

* `Availability.unit`: `MTBF / (MTBF + MTTR)`.
* `Availability.group`: `1 − (1 − a)ᶜ`.
* `Availability.system`: the product over the groups.
* `Availability.Check`: the system's availability is at least the target.

## Main statements

* `Availability.unit_le_one`, `Availability.group_le_one`: shares are at most 1.
* `Availability.group_mono`: **one more copy never lowers a group's availability.**
* `Availability.target_le`: **the system works at least the target share of the time.**

## Implementation notes

The model, not checked here: steady state (long-run averages), independent failures, one
repair crew per copy, switching to a copy is instant and never fails.

## Tags

availability, MTBF, MTTR, redundancy, maintenance, reliability

## Summary

- Contents: share of the time a system works (MTBF, MTTR, copies)
- Results: **at least the target**; one more copy never hurts

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Availability

open Finset

/-- **Availability of a chain of groups** that must all work. -/
def system {n : ℕ} (a : Fin n → ℚ) (c : Fin n → ℕ) : ℚ := ∏ i, group (a i) (c i)

/-- The checker's `systemQ` (over `ℚ`, in `Defs`) is `system`. -/
theorem systemQ_eq {n : ℕ} (a : Fin n → ℚ) (c : Fin n → ℕ) :
    systemQ a c = system a c := by simp only [systemQ, system, Fin.prod_ofFn]

/-- A part's availability is between 0 and 1 (for `MTBF > 0`, `MTTR ≥ 0`). -/
theorem unit_le_one {mtbf mttr : ℚ} (hb : 0 < mtbf) (hr : 0 ≤ mttr) :
    0 ≤ unit mtbf mttr ∧ unit mtbf mttr ≤ 1 := by
  unfold unit
  have hp : 0 < mtbf + mttr := by linarith
  exact ⟨div_nonneg hb.le hp.le, (div_le_one hp).2 (by linarith)⟩

/-- A group's availability is between 0 and 1 (for `0 ≤ a ≤ 1`). -/
theorem group_le_one {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (c : ℕ) :
    0 ≤ group a c ∧ group a c ≤ 1 := by
  unfold group
  have := pow_le_one₀ (sub_nonneg.2 h1) (by linarith : 1 - a ≤ 1) (n := c)
  have := pow_nonneg (sub_nonneg.2 h1) c
  constructor <;> linarith

/-- **One more copy never lowers a group's availability** (for `0 ≤ a ≤ 1`). -/
theorem group_mono {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (c : ℕ) : group a c ≤ group a (c + 1) := by
  unfold group
  have hx : 0 ≤ 1 - a := sub_nonneg.2 h1
  have : (1 - a) ^ (c + 1) ≤ (1 - a) ^ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx c) (by linarith)
  linarith

/-- **The exact check**: every part has `MTBF > 0` and `MTTR ≥ 0`, and the system's
availability is at least `target`. -/
def Check {n : ℕ} (mtbf mttr : Fin n → ℚ) (c : Fin n → ℕ) (target : ℚ) : Prop :=
  (∀ i, 0 < mtbf i ∧ 0 ≤ mttr i) ∧ target ≤ system (fun i => unit (mtbf i) (mttr i)) c

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq {n : ℕ} (mtbf mttr : Fin n → ℚ) (c : Fin n → ℕ) (target : ℚ) :
    CheckQ mtbf mttr c target = Check mtbf mttr c target :=
  by simp only [CheckQ, Check, Englib.Availability.systemQ_eq]

instance {n : ℕ} (mtbf mttr : Fin n → ℚ) (c : Fin n → ℕ) (target : ℚ) :
    Decidable (Check mtbf mttr c target) := by
  unfold Check; infer_instance

/-- **The system works at least the target share of the time**, and at most all of it. -/
theorem target_le {n : ℕ} {mtbf mttr : Fin n → ℚ} {c : Fin n → ℕ} {target : ℚ}
    (h : Check mtbf mttr c target) :
    target ≤ system (fun i => unit (mtbf i) (mttr i)) c ∧
      system (fun i => unit (mtbf i) (mttr i)) c ≤ 1 := by
  refine ⟨h.2, ?_⟩
  unfold system
  apply Finset.prod_le_one₀
  · intro i _
    have hu := unit_le_one (h.1 i).1 (h.1 i).2
    exact (group_le_one hu.1 hu.2 (c i)).1
  · intro i _
    have hu := unit_le_one (h.1 i).1 (h.1 i).2
    exact (group_le_one hu.1 hu.2 (c i)).2

end Englib.Availability
