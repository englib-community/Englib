/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Frame.Ductile.Defs
public import Englib.Civil.Frame.Equilibrium
public import Englib.Core.Reliability.Hierarchy

/-!
# Plane frames: ductile before brittle (capacity design)

A safe frame fails slowly and visibly: its members yield in bending, forming plastic hinges that
rotate, deflect and warn, rather than breaking in shear, which is sudden. And it should yield
in its beams rather than in its columns, whose loss brings down the floors above. Capacity
design makes the brittle or more dangerous strength larger than what the ductile one can
transmit:

* **shear after bending**: a member without span loads carries the shear `(Mₛ + Mₑ) / L`. If
  its shear strength is at least `2 γ M_b / L`, where `M_b` is its bending strength and `γ ≥ 1`
  covers a real strength above the nominal one (overstrength), its shear stays within its
  strength as long as its end moments are at most `γ M_b`, so bending yields first;
* **strong columns, weak beams**: at a joint, the moments of the members balance the applied
  moment. If the columns' bending strengths add up to at least `ρ` times the beams', the
  columns there use at most `γ / ρ` of their joint strength while the beams are within `γ`
  times theirs.

## Main definitions

* `Frame.endMoment s i j`: the moment of member `j` at node `i`.
* `Frame.ShearFirstQ c γ j`: `2 γ bending ≤ shear L`.
* `Frame.JointOKQ c i cols beams ρ`: the members at node `i` are the columns and the beams, and
  `ρ ∑ beams ≤ ∑ columns` in bending strength.

## Main statements

* `Frame.shear_le`: **with end moments within `γ` times the bending strength, the shear is within
  the shear strength**, in every state in equilibrium.
* `Frame.joint_le`: at a joint, the columns' moments balance the applied moment and the beams'.
* `Frame.joint_columns`: **the columns at a joint use at most `γ / ρ` of their bending strength**
  (net of an applied moment) while the beams are within `γ` times theirs.
* `Frame.jointDesign_ok`: the joint check is the general capacity design check
  (`Hierarchy.Design`, `Core.Reliability.Hierarchy`) with the beams as fuses of overstrength `ρ`
  and the columns together as the part they protect.

## Implementation notes

These are the frame cases of capacity design (`Core.Reliability.Hierarchy`, kind
`capacity-design` for any other free body). The shear check compares squares, as the length of
a member is the square root of a rational and so not a coefficient of a `Hierarchy.Part`.
Loads act at nodes, so the shear of a member is constant. The overstrength factor `γ` and the
ratio `ρ` come from a design code (cited, never written from memory) or from tests; that the
real strengths are within `γ` of the nominal ones is evidence. The joint result bounds the sum
of the column moments, not each column: the split between the column above and below depends
on the elastic state. Axial force reduces the bending strength of a column (interaction); the
ratio should be checked with the reduced strengths.

## Tags

capacity design, ductility, brittle failure, shear, strong column weak beam, overstrength

## Summary

- Contents: capacity design of frames (ductile before brittle)
- Results: **shear never reaches its strength before bending does**; **columns at a joint stay
  below a share of their strength while the beams yield**

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

open Finset

namespace Englib

namespace Frame

variable {n m : ℕ} (F : Frame n m)

/-- **Shear after bending**: in a state in equilibrium, if both end moments of member `j` are
at most `γ` times its bending strength and `2 γ bending ≤ shear L`, its shear force is within its
shear strength. -/
theorem shear_le {s : State n m} {c : Capacity m} {γ : ℚ} (h : F.Equilibrium s) {j : Fin m}
    (hj : F.ShearFirstQ c γ j) (hs : |s.ms j| ≤ γ * c.bending j)
    (he : |s.me j| ≤ γ * c.bending j) : |F.shear s j| ≤ c.shear j := by
  obtain ⟨hl, hγ, hv, hb, hq⟩ := hj
  refine abs_div_sqrt_le hv hl ?_
  rw [← h.member j]
  have hsum : |s.ms j + s.me j| ≤ 2 * γ * c.bending j := by
    have := abs_add_le (s.ms j) (s.me j); linarith
  have h2 : (s.ms j + s.me j) ^ 2 ≤ (2 * γ * c.bending j) ^ 2 := by
    rw [abs_le] at hsum
    exact sq_le_sq' hsum.1 hsum.2
  linarith

/-- What the members take in moment at a node is the sum of their moments there. -/
theorem taken_eq_endMoment (s : State n m) (i : Fin n) :
    F.taken s.ms s.me i = ∑ j, F.endMoment s i j := rfl

/-- **Balance of a joint**: the columns' moments at node `i` are within the applied moment plus
the beams' moments. -/
theorem joint_le {s : State n m} {c : Capacity m} (h : F.Equilibrium s) {i : Fin n}
    {cols beams : List (Fin m)} {ρ : ℚ} (hJ : F.JointOKQ c i cols beams ρ) :
    |(cols.map (F.endMoment s i)).sum| ≤
      |s.pm i| + (beams.map fun j => |F.endMoment s i j|).sum := by
  obtain ⟨-, hc, hb, hdis, -, hall, -⟩ := hJ
  set f := F.endMoment s i
  have hd : Disjoint cols.toFinset beams.toFinset := by
    rw [Finset.disjoint_left]
    intro j hjc hjb
    exact hdis j (List.mem_toFinset.1 hjc) (List.mem_toFinset.1 hjb)
  have htot : ∑ j, f j = ∑ j ∈ cols.toFinset ∪ beams.toFinset, f j := by
    refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
    have hn : ¬ (F.start j = i ∨ F.stop j = i) := fun hi => by
      rcases hall j hi with h' | h'
      · exact hj (mem_union_left _ (List.mem_toFinset.2 h'))
      · exact hj (mem_union_right _ (List.mem_toFinset.2 h'))
    push Not at hn
    simp [f, endMoment, hn.1, hn.2]
  have hsplit : (cols.map f).sum + (beams.map f).sum = s.pm i := by
    rw [← List.sum_toFinset f hc, ← List.sum_toFinset f hb, ← sum_union hd, ← htot,
      ← taken_eq_endMoment, h.nodeM]
  have hB : |(beams.map f).sum| ≤ (beams.map fun j => |f j|).sum := by
    rw [← List.sum_toFinset f hb, ← List.sum_toFinset (fun j => |f j|) hb]
    exact abs_sum_le_sum_abs _ _
  have : (cols.map f).sum = s.pm i - (beams.map f).sum := by linarith
  rw [this]
  calc |s.pm i - (beams.map f).sum| ≤ |s.pm i| + |(beams.map f).sum| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **Strong columns, weak beams**: in a state in equilibrium, if the beams at a joint have end
moments within `γ` times their bending strength, then `ρ (|∑ column moments| - |applied
moment|) ≤ γ ∑ column strengths`: the columns use at most `γ / ρ` of their joint strength. -/
theorem joint_columns {s : State n m} {c : Capacity m} (h : F.Equilibrium s) {i : Fin n}
    {cols beams : List (Fin m)} {ρ γ : ℚ} (hJ : F.JointOKQ c i cols beams ρ) (hγ : 0 ≤ γ)
    (hbeam : ∀ j ∈ beams, |F.endMoment s i j| ≤ γ * c.bending j) :
    ρ * (|(cols.map (F.endMoment s i)).sum| - |s.pm i|) ≤ γ * (cols.map c.bending).sum := by
  have h1 := F.joint_le h hJ
  have hρ := hJ.1
  have hr := hJ.2.2.2.2.2.2
  have h2 : (beams.map fun j => |F.endMoment s i j|).sum ≤ γ * (beams.map c.bending).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun j hj => hbeam j hj
  have h3 : ρ * (|(cols.map (F.endMoment s i)).sum| - |s.pm i|) ≤
      ρ * (γ * (beams.map c.bending).sum) :=
    mul_le_mul_of_nonneg_left (by linarith) hρ.le
  have h4 : ρ * (γ * (beams.map c.bending).sum) ≤ γ * (cols.map c.bending).sum := by
    have := mul_le_mul_of_nonneg_left hr hγ
    linarith
  linarith

/-- The joint check as a capacity design: each beam at the joint is a fuse, with its bending
strength both ways and overstrength `ρ`; the columns together are one protected part, whose
demand is the sum of the beams' moments and whose strength is the sum of their bending
strengths. -/
def jointDesign (c : Capacity m) (cols beams : List (Fin m)) (ρ : ℚ) : Hierarchy.Design m :=
  { fuses := fun j => ⟨-c.bending j, c.bending j, ρ⟩
    parts := [⟨beams.map fun j => (j, 1), 0, some (-(cols.map c.bending).sum),
      (cols.map c.bending).sum⟩] }

/-- **The joint check is a capacity design check**: a joint that passes `JointOKQ` passes the
general check of its part (`Hierarchy.Design.PartOKQ`), so with the beams' moments within `ρ`
times their strength, the beams' total moment stays within the columns' total strength
(`Hierarchy.Design.demand_mem`). -/
theorem jointDesign_ok {c : Capacity m} {i : Fin n} {cols beams : List (Fin m)} {ρ : ℚ}
    (hJ : F.JointOKQ c i cols beams ρ) :
    ∀ P ∈ (jointDesign c cols beams ρ).parts, (jointDesign c cols beams ρ).PartOKQ P := by
  have hr := hJ.2.2.2.2.2.2
  intro P hP
  simp only [jointDesign, List.mem_singleton] at hP
  subst hP
  simp only [Hierarchy.Design.PartOKQ, Hierarchy.aboveB, decide_eq_true_eq,
    Hierarchy.Design.upper, Hierarchy.Design.lower,
    Hierarchy.Fuse.top, Hierarchy.Fuse.bot, jointDesign, List.map_map, Function.comp_def,
    zero_le_one, ite_true, one_mul, zero_add, mul_neg, ← neg_mul, List.sum_map_mul_left]
  constructor <;> linarith

end Frame

end Englib
