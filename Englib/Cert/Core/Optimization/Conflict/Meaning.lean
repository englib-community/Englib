/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.Conflict
public import Englib.Core.Optimization.LinearRange

/-!
# Minimal conflicts: what a verified certificate means

The theorem about verified certificates that needs Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMinimalConflict.sound`: each conflict is a minimal set of limits that cannot all
  hold.
-/

@[expose] public section

open Englib.Cert Englib.LinearRange

namespace Englib.Cert

/-- The values of the unknowns `x` meet the row number `i`. -/
def RowMet (rows : Array Row) (x : Nat → Rat) (i : Nat) : Prop :=
  ∀ r, rows[i]? = some r → r.admits (value x r.terms) = true

/-- **Each conflict is real and minimal.** No values of the unknowns meet all its rows; and for any
one of its rows, some values meet all the others. -/
theorem VerifiedMinimalConflict.sound (W : VerifiedMinimalConflict) {c : Conflict}
    (hc : c ∈ W.conflicts) :
    (¬ ∃ x : Nat → Rat, ∀ p ∈ c.using, RowMet W.rows x p.1) ∧
    (∀ p ∈ c.using, ∃ x : Nat → Rat, ∀ q ∈ c.using, q.1 ≠ p.1 → RowMet W.rows x q.1) := by
  have h := W.valid c hc
  rw [Conflict.ok, Bool.and_eq_true] at h
  constructor
  · rintro ⟨x, hx⟩
    have h1 := h.1
    unfold contradicts at h1
    split at h1
    next ts s hcomb =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hs := combine_sound x W.rows c.using ts s hcomb hx
      rw [cancels_sound x h1.1] at hs
      exact absurd h1.2 (not_lt.mpr hs)
    next => simp at h1
  · intro p hp
    obtain ⟨w, _, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 p hp)
    rw [Bool.and_eq_true] at hw
    refine ⟨sparsePoint w.2, fun q hq hne r hr => ?_⟩
    have := List.all_eq_true.mp hw.2 q hq
    rw [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with heq | hm
    · exact absurd heq hne
    · rw [hr] at hm
      exact hm

end Englib.Cert
