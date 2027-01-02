/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.DistanceNetwork
public import Englib.Geomatic.DistanceNetwork

/-!
# Distance networks: what a verified certificate means

The theorem about verified certificates that needs Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDistanceNetwork.sound`: the ranges hold for every placement within the bounds
  that meets the distances, and with a conflict there is no such placement.
-/

@[expose] public section

open Englib.Cert Englib.LinearRange Englib.DistanceNetwork

namespace Englib.Cert

/-- **The distances force the ranges.** Let `v` be displacements from the drawing, within the
stated bounds, that meet every distance. Then the square of each claimed distance lies between the
squares of its limits; and if a conflict is claimed, there are no such displacements. -/
theorem VerifiedDistanceNetwork.sound (W : VerifiedDistanceNetwork) (v : Nat → Rat)
    (hb : Inside W.box v) (hd : ∀ d ∈ W.distances, Holds W.at0 W.dim v d) :
    (∀ r ∈ W.ranges, r.low * r.low ≤ square W.at0 W.dim r.i r.j v ∧
      square W.at0 W.dim r.i r.j v ≤ r.high * r.high) ∧ W.conflict = none := by
  have hv := narrowed_sound hd W.rounds hb
  have hr := rows_admit hv hd
  constructor
  · intro r hm
    have h := W.valid r hm
    unfold NetworkRange.ok at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨_, hl⟩, hh⟩ := h
    split at hl
    next b hlb =>
      split at hh
      next b' hub =>
        have l := lower_le hlb hv hr
        have u := lower_le hub hv hr
        rw [value_negate] at u
        have s := square_range (at0 := W.at0) (dim := W.dim) hv (i := r.i) (j := r.j) l
          (b := -b') (by linarith)
        exact ⟨le_trans (of_decide_eq_true hl) s.1, le_trans s.2 (of_decide_eq_true hh)⟩
      next => simp at hh
    next => simp at hl
  · cases e : W.conflict with
    | none => rfl
    | some y =>
      have h := W.refuted y e
      unfold conflictOk at h
      split at h
      next b hlb =>
        have l := lower_le hlb hv hr
        simp only [value] at l
        exact absurd (of_decide_eq_true h) (not_lt.mpr l)
      next => simp at h

end Englib.Cert
