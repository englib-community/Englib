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

instance (c : Capacity m) (i : Fin n) (cols beams : List (Fin m)) (ρ : Rat) :
    Decidable (F.JointOKQ c i cols beams ρ) := by
  unfold JointOKQ; infer_instance

end Frame

end Englib
