/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.StateMachine.Defs

/-!
# State machines with integer variables

A state machine of a controller or a protocol: states, events, and variables that hold integers
within ranges (a 16-bit counter, a setpoint between 0 and 120, the codes of an enumeration).
A transition leaves a state on an event when its guard holds (each variable within an
interval), enters another state, and assigns new values (`x := k + Σ c · y`). Three properties,
each with a certificate:

* **deterministic**: two transitions that leave the same state on the same event have guards
  that cannot hold together, for any values of the variables in their ranges. No certificate is
  needed beyond the machine: the transitions are sorted by state and event, and only those of
  one group are compared;
* **no deadlock**: from every state that is not final, whatever the values, some transition is
  enabled. The certificate splits the box of values, variable by variable, until each piece lies
  inside the guard of a transition (a tree, checked once per node);
* **every state reachable**: a run from the initial state and values to each state, given as a
  tree of steps with the values after each, which the checker replays exactly.

## Main definitions

* `StateMachine.Machine`, `StateMachine.Machine.Reachable`.

## Main statements

* `StateMachine.Machine.deterministic_sound`: **if the determinism check passes, no values
  enable two transitions leaving one state on one event**.
* `StateMachine.Machine.no_deadlock`: **if a state's tree passes, all values within range
  enable some transition leaving it**.
* `StateMachine.Machine.all_reachable`: **if the reachability check passes, every state is
  reached by some run from the initial state and values, with values within range throughout**.

## Implementation notes

Guards are boxes: each variable within an interval. A guard with a disjunction is several
transitions. No deadlock is shown for all values within range, reachable or not, which is
stronger than needed. That the assignments keep the values within range is checked along the
runs given; for all values, it is a question of integer ranges.

## Summary

- Contents: state machines with integer variables, interval guards and affine assignments
- Results: **determinism, freedom from deadlock and reachability of every state**, each from a
  certificate checked in linear time
-/

@[expose] public section

namespace Englib

namespace StateMachine

namespace Machine

variable {M : Machine}

/-! ### Determinism -/

theorem keyLe_trans {a b c : Trans} (h₁ : keyLe a b = true) (h₂ : keyLe b c = true) :
    keyLe a c = true := by
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

/-- In a sorted machine, an earlier transition has a key at most that of a later one. -/
theorem sorted_le (hs : ∀ i < M.trans.size, i = 0 ∨ keyLe (M.tr (i - 1)) (M.tr i) = true) :
    ∀ d j, j + d < M.trans.size → keyLe (M.tr j) (M.tr (j + d)) = true
  | 0, j, _ => by simp [keyLe]
  | d + 1, j, h => by
    have h1 := sorted_le hs d j (by omega)
    rcases hs (j + d + 1) h with h2 | h2
    · omega
    · simp only [Nat.add_sub_cancel] at h2
      rw [← Nat.add_assoc]
      exact keyLe_trans h1 h2

/-- Disjoint guards are not both enabled by values within range. -/
theorem not_both {g h : Array (Int × Int)} (hd : M.disjoint g h = true) {v : Array Int}
    (hv : M.valid v = true) (hg : M.inCell (fun x => g.getD x (0, 0)) v = true)
    (hh : M.inCell (fun x => h.getD x (0, 0)) v = true) : False := by
  simp only [disjoint, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hd
  obtain ⟨x, hx, hlt⟩ := hd
  simp only [valid, Bool.and_eq_true, inCell, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hv hg hh
  have := hv.2 x hx
  have := hg x hx
  have := hh x hx
  omega

/-- **If the determinism check passes, no values within range enable two transitions that leave
one state on one event.** -/
theorem deterministic_sound {start : Nat → Nat} (h : M.deterministic start = true) {i j : Nat}
    (hi : i < M.trans.size) (hj : j < M.trans.size) (hne : i ≠ j)
    (hk : (M.tr i).src = (M.tr j).src ∧ (M.tr i).ev = (M.tr j).ev) {v : Array Int}
    (hv : M.valid v = true) (h₁ : M.enabled (M.tr i) v = true)
    (h₂ : M.enabled (M.tr j) v = true) : False := by
  -- order the two: `a < b`
  suffices key : ∀ a b, a < b → b < M.trans.size → sameKey (M.tr a) (M.tr b) = true →
      M.disjoint (M.tr a).guard (M.tr b).guard = true by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact not_both (key i j hlt hj (by simp [sameKey, hk.1, hk.2])) hv h₁ h₂
    · exact not_both (key j i hlt hi (by simp [sameKey, hk.1, hk.2])) hv h₂ h₁
  intro a b hab hb hsame
  simp only [deterministic, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hsorted : ∀ i < M.trans.size, i = 0 ∨ keyLe (M.tr (i - 1)) (M.tr i) = true :=
    fun i hi => (h i hi).1.1.1
  obtain ⟨⟨⟨_, hst⟩, hfirst⟩, hgrp⟩ := h b hb
  have ha : start b ≤ a := by
    refine Nat.le_of_not_lt fun hlt => ?_
    rcases hfirst with h0 | hdiff
    · omega
    have h1 := sorted_le hsorted (start b - 1 - a) a (by omega)
    have h2 := sorted_le hsorted (b - (start b - 1)) (start b - 1) (by omega)
    rw [show a + (start b - 1 - a) = start b - 1 by omega] at h1
    rw [show start b - 1 + (b - (start b - 1)) = b by omega] at h2
    simp only [sameKey, keyLe, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hsame h1 h2 hdiff
    omega
  have := (hgrp (a - start b) (by omega)).2
  rwa [show start b + (a - start b) = a by omega] at this

/-! ### No deadlock -/

/-- **A tree that passes shows a way out for all values of its cell**: some transition leaving
the state is enabled. -/
theorem covers_sound {s : Nat} :
    ∀ (b : Nat → Int × Int) (c : Cover), M.covers s b c = true → ∀ v, M.inCell b v = true →
      ∃ i < M.trans.size, (M.tr i).src = s ∧ M.enabled (M.tr i) v = true
  | b, .leaf t, h, v, hv => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨ht, hs⟩, hin⟩ := h
    refine ⟨t, ht, hs, ?_⟩
    simp only [enabled, inCell, cellIn, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hin hv ⊢
    intro x hx
    have := hin x hx
    have := hv x hx
    omega
  | b, .split x c le gt, h, v, hv => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx, hle⟩, hgt⟩ := h
    by_cases hc : v.getD x 0 ≤ c
    · refine covers_sound _ le hle v ?_
      simp only [inCell, setCell, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hv ⊢
      intro y hy
      have := hv y hy
      by_cases hyx : y = x
      · subst hyx; simp only [ite_true, decide_eq_true_eq]; omega
      · simp only [hyx, ite_false, decide_eq_true_eq]; omega
    · refine covers_sound _ gt hgt v ?_
      simp only [inCell, setCell, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hv ⊢
      intro y hy
      have := hv y hy
      by_cases hyx : y = x
      · subst hyx; simp only [ite_true, decide_eq_true_eq]; omega
      · simp only [hyx, ite_false, decide_eq_true_eq]; omega

/-- **If a state's tree passes, it has no deadlock**: all values within the ranges of the
variables enable some transition leaving the state. -/
theorem no_deadlock {s : Nat} {c : Cover} (h : M.covers s M.rangeCell c = true) {v : Array Int}
    (hv : M.valid v = true) : ∃ i < M.trans.size, (M.tr i).src = s ∧ M.enabled (M.tr i) v = true :=
  covers_sound _ c h v (by simp only [valid, Bool.and_eq_true] at hv; exact hv.2)

/-! ### Reachability -/

/-- **The states and values reached** from the initial state and values, by transitions that are
enabled when taken and leave the values within range. -/
inductive Reachable (M : Machine) : Nat → Array Int → Prop where
  /-- The start (its values within range). -/
  | init : M.valid M.initVal = true → Reachable M M.init M.initVal
  /-- One more transition. -/
  | step {s : Nat} {v : Array Int} (i : Nat) : Reachable M s v → i < M.trans.size →
      (M.tr i).src = s → M.enabled (M.tr i) v = true → M.valid (apply (M.tr i) v) = true →
      Reachable M (M.tr i).dst (apply (M.tr i) v)

/-- Every witness that passes is reached. -/
theorem witness_reached {w : Array Witness} (h : ∀ k < w.size, M.witnessOk w k = true) :
    ∀ (n k : Nat) (x : Witness), k < n → w[k]? = some x → Reachable M x.state x.val
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, x, _, hx => by
    have hk : k < w.size := (Array.getElem?_eq_some_iff.1 hx).1
    have hok := h k hk
    simp only [witnessOk, hx] at hok
    cases hp : x.parent with
    | none =>
      simp only [hp, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hs, hv⟩, hvalid⟩ := hok
      rw [hs, hv]
      exact .init hvalid
    | some p =>
      simp only [hp] at hok
      cases hy : w[p]? with
      | none => simp [hy] at hok
      | some y =>
        simp only [hy, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨hpk, ht⟩, hsrc⟩, hen⟩, hdst⟩, hval⟩, hvalid⟩ := hok
        have hry := witness_reached h n p y (by
          have := (Array.getElem?_eq_some_iff.1 hx).1
          omega) hy
        rw [← hdst, hval]
        rw [hval] at hvalid
        exact .step _ hry ht hsrc hen hvalid

/-- **If the reachability check passes, every state is reached** by some run from the initial
state and values, with values within range throughout. -/
theorem all_reachable {w : Array Witness} {wit : Nat → Nat} (h : M.reachable w wit = true)
    {s : Nat} (hs : s < M.nS) : ∃ v, Reachable M s v := by
  simp only [reachable, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hw := h.2 s hs
  cases hx : w[wit s]? with
  | none => simp [hx] at hw
  | some x =>
    simp only [hx, Option.map_some, beq_iff_eq, Option.some.injEq] at hw
    refine ⟨x.val, ?_⟩
    rw [← hw]
    exact witness_reached h.1 (wit s + 1) (wit s) x (Nat.lt_succ_self _) hx

end Machine

end StateMachine

end Englib
