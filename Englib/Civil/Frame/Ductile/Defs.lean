/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Frame.Equilibrium.Defs

/-!
# Plane frames: ductile before brittle (capacity design): definitions

The definitions of `Englib.Civil.Frame.Ductile` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Frame

variable {n m : Nat} (F : Frame n m)

/-- The moment of member `j` at node `i`: `ms` if it starts there, `me` if it ends there. -/
def endMoment (s : State n m) (i : Fin n) (j : Fin m) : Rat :=
  (if F.start j = i then s.ms j else 0) + (if F.stop j = i then s.me j else 0)

/-- Shear before bending is ruled out for member `j`: its shear strength carries the shear of
both its ends at `γ` times their bending strength, `2 γ bending ≤ shear L` (compared squared). -/
def ShearFirstQ (c : Capacity m) (γ : Rat) (j : Fin m) : Prop :=
  0 < F.lenSq j ∧ 0 ≤ γ ∧ 0 ≤ c.shear j ∧ 0 ≤ c.bending j ∧
    (2 * γ * c.bending j) ^ 2 ≤ c.shear j ^ 2 * F.lenSq j

instance (c : Capacity m) (γ : Rat) (j : Fin m) : Decidable (F.ShearFirstQ c γ j) := by
  unfold ShearFirstQ; infer_instance

/-- At node `i`, the members are the columns `cols` and the beams `beams` (each listed once,
every member at the node listed), and the columns are stronger in bending than the beams by
the ratio `ρ > 0`: `ρ ∑ beams ≤ ∑ columns`. -/
def JointOKQ (c : Capacity m) (i : Fin n) (cols beams : List (Fin m)) (ρ : Rat) : Prop :=
  0 < ρ ∧ cols.Nodup ∧ beams.Nodup ∧ (∀ j ∈ cols, j ∉ beams) ∧
    (∀ j ∈ cols ++ beams, F.start j = i ∨ F.stop j = i) ∧
    (∀ j, F.start j = i ∨ F.stop j = i → j ∈ cols ∨ j ∈ beams) ∧
    ρ * (beams.map c.bending).sum ≤ (cols.map c.bending).sum

/-- The conditions of `JointOKQ` that concern the joint's own lists: all but "every member at
the node is listed", which `JointsComplete` checks for all joints at once. -/
def JointLocalQ (c : Capacity m) (i : Fin n) (cols beams : List (Fin m)) (ρ : Rat) : Prop :=
  0 < ρ ∧ cols.Nodup ∧ beams.Nodup ∧ (∀ j ∈ cols, j ∉ beams) ∧
    (∀ j ∈ cols ++ beams, F.start j = i ∨ F.stop j = i) ∧
    ρ * (beams.map c.bending).sum ≤ (cols.map c.bending).sum

/-- Decided over the joint's lists (not by going through every member of the frame). -/
instance (c : Capacity m) (i : Fin n) (cols beams : List (Fin m)) (ρ : Rat) :
    Decidable (F.JointLocalQ c i cols beams ρ) := by
  unfold JointLocalQ
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ (List.decidableBAll _ cols)
      (@instDecidableAnd _ _ (List.decidableBAll _ (cols ++ beams)) inferInstance))))

/-- Every member at a listed joint is listed there, checked member by member: `jointOf i` is the
index of the joint at node `i` (any number for the other nodes), and each member is looked up
at the joints of its two ends, so the check is linear in the size of the frame. -/
def JointsComplete (js : Array (Fin n × List (Fin m) × List (Fin m) × Rat))
    (jointOf : Fin n → Nat) : Prop :=
  (∀ k ∈ List.range js.size, ∀ J ∈ js[k]?, jointOf J.1 = k) ∧
    ∀ j, (∀ J ∈ js[jointOf (F.start j)]?, J.1 = F.start j → j ∈ J.2.1 ∨ j ∈ J.2.2.1) ∧
      (∀ J ∈ js[jointOf (F.stop j)]?, J.1 = F.stop j → j ∈ J.2.1 ∨ j ∈ J.2.2.1)

instance (js : Array (Fin n × List (Fin m) × List (Fin m) × Rat)) (jointOf : Fin n → Nat) :
    Decidable (F.JointsComplete js jointOf) := by
  unfold JointsComplete; infer_instance

/-- The two checks give `JointOKQ` at every joint. -/
theorem jointOK_of {c : Capacity m} {js : Array (Fin n × List (Fin m) × List (Fin m) × Rat)}
    {jointOf : Fin n → Nat} (hl : ∀ J ∈ js, F.JointLocalQ c J.1 J.2.1 J.2.2.1 J.2.2.2)
    (hc : F.JointsComplete js jointOf) : ∀ J ∈ js, F.JointOKQ c J.1 J.2.1 J.2.2.1 J.2.2.2 := by
  intro J hJ
  obtain ⟨k, hk, e⟩ := Array.mem_iff_getElem.1 hJ
  have hget : js[k]? = some J := by rw [Array.getElem?_eq_getElem hk, e]
  have hat : jointOf J.1 = k := hc.1 k (List.mem_range.2 hk) J hget
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl J hJ
  refine ⟨h1, h2, h3, h4, h5, fun j hj => ?_, h6⟩
  rcases hj with hj | hj
  · exact (hc.2 j).1 J (by rw [hj, hat]; exact hget) hj.symm
  · exact (hc.2 j).2 J (by rw [hj, hat]; exact hget) hj.symm

end Frame

end Englib
