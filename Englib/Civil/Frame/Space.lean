/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Space frames: beams joined rigidly in three dimensions

## Main definitions

* `SpaceFrame`: nodes, straight members and the orientation of each member's cross-section.
* `SpaceFrame.State`: the force and moment vectors at the start of each member, the moment
  vector at its end, and the load plus reaction (force and moment) at each node.
* `SpaceFrame.Equilibrium`: balance of every member and every node, six components each.
* `SpaceFrame.Capacity`, `SpaceFrame.StrengthOK`: strength of the members in their own axes.

## Main statements

* `SpaceFrame.Equilibrium.force`, `moment`: **loads and reactions balance**, in each of the
  three directions, for forces and for moments about the origin.
* `SpaceFrame.strength`: the exact check bounds the axial force, both shear forces, the torque
  and both bending moments **everywhere in every member**, over the real numbers, and the
  axial force and the two bending moments together use at most the whole strength.

## Implementation notes

A member's axes are `e₁ = d` (from its start to its end), `e₂` (`orient`, given and checked to
be perpendicular to `d`, for example the direction of the web) and `e₃ = d × e₂`. They are not
of length one, so that everything stays rational: a component along `e` is `v · e / |e|`, and
the checks compare squares. Loads act at nodes: put a node where a load acts.

An equilibrium within the strength is not the elastic state. For ductile members, the static
theorem of plasticity says that the frame carries the loads: **that theorem, ductility and the
chosen interaction (linear in the axial force and the two bending moments) are evidence here**,
like the strengths themselves, which come from a design code or tests. Buckling (of members,
lateral-torsional or local), warping, deflections, joints and the effect of deflections on the
forces (second order) are not covered.

## Tags

space frame, rigid joint, equilibrium, static theorem, interaction, torsion

## Summary

- Contents: frames in three dimensions with rigid joints; member axes without square roots
- Results: global balance of forces and moments; **strength everywhere in every member** (axial, two
  shears, torque, two bending moments) from checks at its ends

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

open Finset

namespace Englib

/-- A vector of three exact components. -/
abbrev Vec3 := Fin 3 → ℚ

namespace Vec3

/-- Dot product. -/
def dot (u v : Vec3) : ℚ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Cross product (right-handed). -/
def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Squared length. -/
def normSq (u : Vec3) : ℚ := dot u u

end Vec3

open Vec3

/-- A space frame with `n` nodes and `m` members. -/
structure SpaceFrame (n m : ℕ) where
  /-- Position of each node. -/
  pos : Fin n → Vec3
  /-- Start node of each member. -/
  start : Fin m → Fin n
  /-- End node of each member. -/
  stop : Fin m → Fin n
  /-- Second axis `e₂` of each member's cross-section (perpendicular to the member; checked). -/
  orient : Fin m → Vec3

namespace SpaceFrame

variable {n m : ℕ} (F : SpaceFrame n m)

/-- Forces on the members and at the nodes, in the global axes. -/
structure State (n m : ℕ) where
  /-- Force at the start of each member, acting on it (the force at its end is the opposite). -/
  f : Fin m → Vec3
  /-- Moment at the start of each member, acting on it. -/
  ms : Fin m → Vec3
  /-- Moment at the end of each member, acting on it. -/
  me : Fin m → Vec3
  /-- Force load plus reaction at each node. -/
  p : Fin n → Vec3
  /-- Moment load plus reaction at each node. -/
  pm : Fin n → Vec3

/-- A member, from its start to its end: the first axis `e₁`. -/
def d (j : Fin m) : Vec3 := fun k => F.pos (F.stop j) k - F.pos (F.start j) k

/-- The third axis `e₃ = d × e₂` of a member. -/
def e3 (j : Fin m) : Vec3 := cross (F.d j) (F.orient j)

/-- What the members take at a node: `a` at their start, `b` at their end. -/
def taken (a b : Fin m → ℚ) (i : Fin n) : ℚ :=
  ∑ j, ((if F.start j = i then a j else 0) + if F.stop j = i then b j else 0)

/-- Balance of every member (moments about its start) and every node (forces and moments),
component by component. -/
structure Equilibrium (s : State n m) : Prop where
  /-- Moments of a member: `ms + me = d × f`. -/
  member : ∀ j k, s.ms j k + s.me j k = cross (F.d j) (s.f j) k
  /-- Forces at a node. -/
  nodeF : ∀ i k, F.taken (fun j => s.f j k) (fun j => -s.f j k) i = s.p i k
  /-- Moments at a node. -/
  nodeM : ∀ i k, F.taken (fun j => s.ms j k) (fun j => s.me j k) i = s.pm i k

/-- The check of equilibrium is exact. -/
instance decidableEquilibrium (s : State n m) : Decidable (F.Equilibrium s) :=
  decidable_of_iff ((∀ j k, s.ms j k + s.me j k = cross (F.d j) (s.f j) k) ∧
      (∀ i k, F.taken (fun j => s.f j k) (fun j => -s.f j k) i = s.p i k) ∧
      ∀ i k, F.taken (fun j => s.ms j k) (fun j => s.me j k) i = s.pm i k)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- Weighted total of what the members take. -/
theorem sum_mul_taken (c : Fin n → ℚ) (a b : Fin m → ℚ) :
    ∑ i, c i * F.taken a b i = ∑ j, (c (F.start j) * a j + c (F.stop j) * b j) := by
  simp only [taken, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_add, sum_add_distrib]

namespace Equilibrium

variable {F} {s : State n m}

/-- **Loads and reactions balance** in each direction `k`. -/
theorem force (h : F.Equilibrium s) (k : Fin 3) : ∑ i, s.p i k = 0 := by
  have := F.sum_mul_taken (fun _ => 1) (fun j => s.f j k) (fun j => -s.f j k)
  simpa [h.nodeF] using this

/-- A coordinate times a force component, summed over the nodes: minus the same over the
members, with the member's extent. -/
theorem sum_pos_mul (h : F.Equilibrium s) (a b : Fin 3) :
    ∑ i, F.pos i a * s.p i b = -∑ j, F.d j a * s.f j b := by
  have := F.sum_mul_taken (fun i => F.pos i a) (fun j => s.f j b) (fun j => -s.f j b)
  simp only [h.nodeF] at this
  rw [this, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [d]
  ring

/-- **Moments of loads and reactions balance** about the origin, in each direction `k`. -/
theorem moment (h : F.Equilibrium s) (k : Fin 3) :
    ∑ i, (s.pm i k + cross (F.pos i) (s.p i) k) = 0 := by
  have hm := F.sum_mul_taken (fun _ => 1) (fun j => s.ms j k) (fun j => s.me j k)
  simp only [h.nodeM, one_mul] at hm
  rw [sum_add_distrib, hm]
  have hc : ∀ j, s.ms j k + s.me j k = cross (F.d j) (s.f j) k := fun j => h.member j k
  simp only [hc]
  fin_cases k <;>
  · simp only [cross, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [sum_sub_distrib, sum_sub_distrib, sum_pos_mul h, sum_pos_mul h]
    ring

end Equilibrium

/-- Strengths of each member, and the bounds the solver claims for its axial force and its
bending moments (all checked). -/
structure Capacity (m : ℕ) where
  /-- Axial strength. -/
  axial : Fin m → ℚ
  /-- Shear strength along `e₂`. -/
  shear2 : Fin m → ℚ
  /-- Shear strength along `e₃`. -/
  shear3 : Fin m → ℚ
  /-- Torsional strength. -/
  torsion : Fin m → ℚ
  /-- Bending strength about `e₂`. -/
  bending2 : Fin m → ℚ
  /-- Bending strength about `e₃`. -/
  bending3 : Fin m → ℚ
  /-- Claimed bound of the axial force. -/
  boundN : Fin m → ℚ
  /-- Claimed bound of the bending moment about `e₂`. -/
  bound2 : Fin m → ℚ
  /-- Claimed bound of the bending moment about `e₃`. -/
  bound3 : Fin m → ℚ

/-- `(v · e)² ≤ b² |e|²`: the component of `v` along `e` is at most `b` in size. -/
def CompLE (v e : Vec3) (b : ℚ) : Prop := dot v e ^ 2 ≤ b ^ 2 * normSq e

instance (v e : Vec3) (b : ℚ) : Decidable (CompLE v e b) := by unfold CompLE; infer_instance

/-- Exact strength check of one member: its axes, the force components, the moment components
at both ends, and the interaction of axial force and bending. -/
def MemberOK (s : State n m) (c : Capacity m) (j : Fin m) : Prop :=
  (0 < normSq (F.d j) ∧ dot (F.d j) (F.orient j) = 0 ∧ 0 < normSq (F.orient j) ∧
    0 < normSq (F.e3 j)) ∧
  (0 < c.axial j ∧ 0 ≤ c.shear2 j ∧ 0 ≤ c.shear3 j ∧ 0 ≤ c.torsion j ∧ 0 < c.bending2 j ∧
    0 < c.bending3 j ∧ 0 ≤ c.boundN j ∧ 0 ≤ c.bound2 j ∧ 0 ≤ c.bound3 j) ∧
  CompLE (s.f j) (F.d j) (c.boundN j) ∧ CompLE (s.f j) (F.orient j) (c.shear2 j) ∧
  CompLE (s.f j) (F.e3 j) (c.shear3 j) ∧
  CompLE (s.ms j) (F.d j) (c.torsion j) ∧ CompLE (s.me j) (F.d j) (c.torsion j) ∧
  CompLE (s.ms j) (F.orient j) (c.bound2 j) ∧ CompLE (s.me j) (F.orient j) (c.bound2 j) ∧
  CompLE (s.ms j) (F.e3 j) (c.bound3 j) ∧ CompLE (s.me j) (F.e3 j) (c.bound3 j) ∧
  c.boundN j / c.axial j + c.bound2 j / c.bending2 j + c.bound3 j / c.bending3 j ≤ 1

instance decidableMemberOK (s : State n m) (c : Capacity m) (j : Fin m) :
    Decidable (F.MemberOK s c j) := by
  unfold MemberOK; infer_instance

/-- Every member passes. -/
def StrengthOK (s : State n m) (c : Capacity m) : Prop := ∀ j, F.MemberOK s c j

instance decidableStrengthOK (s : State n m) (c : Capacity m) :
    Decidable (F.StrengthOK s c) := by
  unfold StrengthOK; infer_instance

/-- The component along `e` (real number): `v · e / |e|`. -/
noncomputable def comp (v e : Vec3) : ℝ := (dot v e : ℝ) / √(normSq e : ℝ)

/-- The moment vector inside member `j` at the fraction `t` of its length, acting on the part
after the cut (balance of the part before it): `−ms + t (d × f)`. -/
def innerMoment (s : State n m) (j : Fin m) (t : ℚ) : Vec3 :=
  fun k => -s.ms j k + t * cross (F.d j) (s.f j) k

/-- Axial force of a member (its sign is not needed). -/
noncomputable def axial (s : State n m) (j : Fin m) : ℝ := comp (s.f j) (F.d j)

/-- Shear force of a member along `e₂`. -/
noncomputable def shear2 (s : State n m) (j : Fin m) : ℝ := comp (s.f j) (F.orient j)

/-- Shear force of a member along `e₃`. -/
noncomputable def shear3 (s : State n m) (j : Fin m) : ℝ := comp (s.f j) (F.e3 j)

/-- Torque inside member `j` at the fraction `t` of its length. -/
noncomputable def torque (s : State n m) (j : Fin m) (t : ℚ) : ℝ :=
  comp (F.innerMoment s j t) (F.d j)

/-- Bending moment about `e₂` inside member `j` at the fraction `t` of its length. -/
noncomputable def moment2 (s : State n m) (j : Fin m) (t : ℚ) : ℝ :=
  comp (F.innerMoment s j t) (F.orient j)

/-- Bending moment about `e₃` inside member `j` at the fraction `t` of its length. -/
noncomputable def moment3 (s : State n m) (j : Fin m) (t : ℚ) : ℝ :=
  comp (F.innerMoment s j t) (F.e3 j)

/-- A component bounded by `b` in squares is bounded by `b`. -/
theorem abs_comp_le {v e : Vec3} {b : ℚ} (hb : 0 ≤ b) (he : 0 < normSq e) (h : CompLE v e b) :
    |comp v e| ≤ b := by
  have hl' : (0 : ℝ) < normSq e := by exact_mod_cast he
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have h' : (dot v e : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * normSq e := by exact_mod_cast h
  unfold comp
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hl'), div_le_iff₀ (Real.sqrt_pos.mpr hl')]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hb' (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hl'.le]
  exact h'

/-- Inside a member in equilibrium, a moment component is between those at its ends:
`innerMoment · e = (1 − t)(−ms · e) + t (me · e)`. -/
theorem dot_innerMoment {s : State n m} (h : F.Equilibrium s) (j : Fin m) (t : ℚ) (e : Vec3) :
    dot (F.innerMoment s j t) e = (1 - t) * -dot (s.ms j) e + t * dot (s.me j) e := by
  simp only [dot, innerMoment, ← h.member j]
  ring

/-- A moment component inside a member is bounded by `b` when it is at both ends. -/
theorem abs_comp_innerMoment_le {s : State n m} (h : F.Equilibrium s) (j : Fin m) {t : ℚ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) {e : Vec3} {b : ℚ} (hb : 0 ≤ b) (he : 0 < normSq e)
    (hs : CompLE (s.ms j) e b) (hm : CompLE (s.me j) e b) :
    |comp (F.innerMoment s j t) e| ≤ b := by
  refine abs_comp_le hb he ?_
  unfold CompLE at *
  rw [F.dot_innerMoment h j t e]
  have hn : 0 ≤ normSq e := he.le
  set x := dot (s.ms j) e
  set y := dot (s.me j) e
  set B := b ^ 2 * normSq e
  -- (1 − t)(−x) + t y is a convex combination: its square is at most the larger square
  have key : ((1 - t) * -x + t * y) ^ 2 ≤ (1 - t) * x ^ 2 + t * y ^ 2 := by
    nlinarith [sq_nonneg (x + y), mul_nonneg h0 (sub_nonneg.mpr h1)]
  nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left hm h0]

/-- **Strength everywhere**: at any point of any member, the axial force and the two bending
moments together use at most the whole strength, and each shear force and the torque is
within its strength. -/
theorem strength {s : State n m} {c : Capacity m} (h : F.Equilibrium s)
    (hc : F.StrengthOK s c) (j : Fin m) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |F.axial s j| / c.axial j + |F.moment2 s j t| / c.bending2 j +
        |F.moment3 s j t| / c.bending3 j ≤ 1 ∧
      |F.shear2 s j| ≤ c.shear2 j ∧ |F.shear3 s j| ≤ c.shear3 j ∧
      |F.torque s j t| ≤ c.torsion j := by
  obtain ⟨⟨hd, -, ho, h3⟩, ⟨ha, hv2, hv3, ht, hb2, hb3, hN, hB2, hB3⟩, eN, e2, e3, et1, et2,
    em21, em22, em31, em32, hi⟩ := hc j
  have kN : |F.axial s j| ≤ c.boundN j := abs_comp_le hN hd eN
  have k2 : |F.moment2 s j t| ≤ c.bound2 j :=
    F.abs_comp_innerMoment_le h j h0 h1 hB2 ho em21 em22
  have k3 : |F.moment3 s j t| ≤ c.bound3 j :=
    F.abs_comp_innerMoment_le h j h0 h1 hB3 h3 em31 em32
  refine ⟨?_, abs_comp_le hv2 ho e2, abs_comp_le hv3 h3 e3,
    F.abs_comp_innerMoment_le h j h0 h1 ht hd et1 et2⟩
  have ha' : (0 : ℝ) < c.axial j := by exact_mod_cast ha
  have hb2' : (0 : ℝ) < c.bending2 j := by exact_mod_cast hb2
  have hb3' : (0 : ℝ) < c.bending3 j := by exact_mod_cast hb3
  have hi' : ((c.boundN j / c.axial j + c.bound2 j / c.bending2 j +
      c.bound3 j / c.bending3 j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hi
  push_cast at hi'
  have q1 := div_le_div_of_nonneg_right kN ha'.le
  have q2 := div_le_div_of_nonneg_right k2 hb2'.le
  have q3 := div_le_div_of_nonneg_right k3 hb3'.le
  linarith

end SpaceFrame

end Englib
