/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Materials.Laminate.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Laminates of thin plies (classical laminate theory)

A laminate is a stack of thin plies, each stiff and strong along its fibres and weaker across them.
Forces and moments stretch and bend it; the strain is the same linear function of the height in
every ply, and each ply answers with its own stiffness. This file proves that an exact test on
the two faces of each ply, at the ends of the ranges of the loads, decides whether a criterion of
first failure holds **at every height, for every load in the ranges**.

## Main definitions

* `Laminate.Layer.stress`: Hooke's law of a ply, turned to the direction of its fibres.
* `Laminate.Balanced`: a deformation in balance with loads: the forces are the integrals of the
  stresses over the thickness, the moments those of the stresses times the height.
* `Laminate.Crit.Holds`: the criterion over the real numbers.

## Main statements

* `Laminate.loads_eq`: the stiffness matrices `A`, `B`, `D`: the integrals are the sums that the
  checker computes.
* `Laminate.Crit.holds_mix`: the admissible stresses form a convex set.
* `Laminate.Data.holds`: **every ply holds, at every height, for every load in its range**.
* `Laminate.Data.exists_unique_balanced`: each load has exactly one deformation.

## Implementation notes

Thin plies in plane stress, perfectly bonded, linear and elastic; no stress from cure, moisture or
temperature; no peeling at free edges, no buckling. Loads are for a unit of width.

## References

* A. T. Nettles, *Basic Mechanics of Laminated Composite Plates*, NASA Reference Publication 1351,
  1994, <https://ntrs.nasa.gov/api/citations/19950009349/downloads/19950009349.pdf>
* D. Roylance, *Laminated composite plates*, module of the course 3.11 of the Massachusetts
  Institute of Technology, 2000, <https://web.mit.edu/course/3/3.11/www/modules/laminates.pdf>
* F. Roode, *Strength criteria for composite materials (a literature survey)*, NASA TM-77001,
  equations 18 and 19 (the Tsai–Wu criterion and the condition on its interaction),
  <https://ntrs.nasa.gov/api/citations/19830015090/downloads/19830015090.pdf>

## Tags

composite, laminate, classical laminate theory, first ply failure, Tsai-Wu, maximum stress

## Summary

- Contents: laminates of thin plies under forces and moments (classical laminate theory)
- Results: **first ply failure excluded at every height, for every load in ranges**

## Field

ANZSRC 2020 `401602`
-/

@[expose] public section

namespace Englib

namespace Laminate

/-! ### Linear maps -/

@[ext] theorem V3.ext' {F : Type*} {a b : V3 F} (h1 : a.x = b.x) (h2 : a.y = b.y)
    (h3 : a.s = b.s) : a = b := by
  cases a; cases b; simp_all

section Linear

variable {F : Type*} [Field F]

theorem Layer.stress_addMul (L : Layer F) (a : V3 F) (c : F) (b : V3 F) :
    L.stress (a.addMul c b) = (L.stress a).addMul c (L.stress b) := by
  apply V3.ext' <;> simp only [stress, strain, V3.addMul] <;> ring

theorem Layer.turn_addMul (L : Layer F) (a : V3 F) (c : F) (b : V3 F) :
    L.turn (a.addMul c b) = (L.turn a).addMul c (L.turn b) := by
  apply V3.ext' <;> simp only [turn, V3.addMul] <;> ring

theorem at_addMul (a : Pair F) (c : F) (b : Pair F) (z : F) :
    at_ (a.addMul c b) z = (at_ a z).addMul c (at_ b z) := by
  apply V3.ext' <;> simp only [at_, Pair.addMul, V3.addMul] <;> ring

end Linear

/-- A pair of fractions as real numbers. -/
def Pair.real (a : Pair ℚ) : Pair ℝ := (a.1.map (Rat.cast ·), a.2.map (Rat.cast ·))

/-- A ply over the reals. -/
def Layer.real (L : Layer ℚ) : Layer ℝ := L.map (Rat.cast ·)

theorem V3.cast_addMul (a : V3 ℚ) (c : ℚ) (b : V3 ℚ) :
    (a.addMul c b).map (Rat.cast · : ℚ → ℝ) =
      (a.map (Rat.cast ·)).addMul (c : ℝ) (b.map (Rat.cast ·)) := by
  apply V3.ext' <;> simp only [map, addMul] <;> push_cast <;> rfl

theorem Pair.real_addMul (a : Pair ℚ) (c : ℚ) (b : Pair ℚ) :
    (a.addMul c b).real = a.real.addMul (c : ℝ) b.real := by
  simp only [real, addMul, V3.cast_addMul]

theorem Layer.cast_stress (L : Layer ℚ) (e : V3 ℚ) :
    (L.stress e).map (Rat.cast · : ℚ → ℝ) = L.real.stress (e.map (Rat.cast ·)) := by
  apply V3.ext' <;> simp only [V3.map, stress, strain, real, map] <;> push_cast <;> rfl

theorem Layer.cast_turn (L : Layer ℚ) (e : V3 ℚ) :
    (L.turn e).map (Rat.cast · : ℚ → ℝ) = L.real.turn (e.map (Rat.cast ·)) := by
  apply V3.ext' <;> simp only [V3.map, turn, real, map] <;> push_cast <;> rfl

/-! ### The balance of forces and moments -/

/-- The force `∫ σ dz` and the moment `∫ σ z dz` of one ply for a unit of width, in the axes of the
laminate, for the deformation `d`. -/
noncomputable def plyLoadsReal (L : Layer ℝ) (d : Pair ℝ) : Pair ℝ :=
  let t := fun z => L.turn (L.stress (at_ d z))
  (⟨∫ z in L.z1..L.z2, (t z).x, ∫ z in L.z1..L.z2, (t z).y, ∫ z in L.z1..L.z2, (t z).s⟩,
    ⟨∫ z in L.z1..L.z2, z * (t z).x, ∫ z in L.z1..L.z2, z * (t z).y,
      ∫ z in L.z1..L.z2, z * (t z).s⟩)

/-- The forces and moments of all plies. -/
noncomputable def loadsReal (l : List (Layer ℝ)) (d : Pair ℝ) : Pair ℝ :=
  l.foldr (fun L a => a.addMul 1 (plyLoadsReal L d)) Pair.zero

/-- **The deformation `d` is in balance with the loads `n`** (forces `Nx, Ny, Nxy` and moments
`Mx, My, Mxy` for a unit of width). -/
def Balanced (l : List (Layer ℚ)) (d n : Pair ℝ) : Prop := loadsReal (l.map Layer.real) d = n

/-- The integrals of a stress that is linear in the height. -/
theorem integral_linear (a b z1 z2 : ℝ) :
    (∫ z in z1..z2, (a + z * b)) = (z2 - z1) * a + (z2 ^ 2 - z1 ^ 2) / 2 * b ∧
      (∫ z in z1..z2, z * (a + z * b)) =
        (z2 ^ 2 - z1 ^ 2) / 2 * a + (z2 ^ 3 - z1 ^ 3) / 3 * b := by
  constructor
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z1) (b := z2)
      (f := fun z => z * a + z ^ 2 / 2 * b) (f' := fun z => a + z * b)
      (fun z _ => by
        have h1 := (hasDerivAt_id' z).mul_const a
        have h2 := ((hasDerivAt_pow 2 z).div_const 2).mul_const b
        refine (h1.add h2).congr_deriv ?_
        push_cast; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h]; ring
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z1) (b := z2)
      (f := fun z => z ^ 2 / 2 * a + z ^ 3 / 3 * b) (f' := fun z => z * (a + z * b))
      (fun z _ => by
        have h1 := ((hasDerivAt_pow 2 z).div_const 2).mul_const a
        have h2 := ((hasDerivAt_pow 3 z).div_const 3).mul_const b
        refine (h1.add h2).congr_deriv ?_
        push_cast; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h]; ring

/-- The forces and moments of a ply over the reals, as the sums of classical laminate theory. -/
theorem plyLoadsReal_eq (L : Layer ℝ) (d : Pair ℝ) :
    plyLoadsReal L d =
      let t := L.turn (L.stress d.1)
      let k := L.turn (L.stress d.2)
      let w0 := L.z2 - L.z1
      let w1 := (L.z2 ^ 2 - L.z1 ^ 2) / 2
      let w2 := (L.z2 ^ 3 - L.z1 ^ 3) / 3
      ((V3.zero.addMul w0 t).addMul w1 k, (V3.zero.addMul w1 t).addMul w2 k) := by
  have h : ∀ z, L.turn (L.stress (at_ d z)) =
      (L.turn (L.stress d.1)).addMul z (L.turn (L.stress d.2)) := fun z => by
    rw [at_, L.stress_addMul, L.turn_addMul]
  simp only [plyLoadsReal, h, V3.addMul, V3.zero, zero_add, Prod.mk.injEq, V3.mk.injEq]
  exact ⟨⟨(integral_linear _ _ _ _).1, (integral_linear _ _ _ _).1, (integral_linear _ _ _ _).1⟩,
    (integral_linear _ _ _ _).2, (integral_linear _ _ _ _).2, (integral_linear _ _ _ _).2⟩

theorem plyLoads_real (L : Layer ℚ) (d : Pair ℚ) :
    (plyLoads L d).real = plyLoadsReal L.real d.real := by
  rw [plyLoadsReal_eq]
  simp only [plyLoads, Pair.real, V3.cast_addMul, L.cast_turn, L.cast_stress]
  have hz : (V3.zero : V3 ℚ).map (Rat.cast · : ℚ → ℝ) = V3.zero := by
    simp [V3.zero, V3.map]
  rw [hz]
  simp only [Layer.real, Layer.map]
  push_cast
  rfl

/-- **The stiffness of the laminate**: the sums that the checker computes are the integrals of the
stresses. -/
theorem loads_eq (l : List (Layer ℚ)) (d : Pair ℚ) :
    (loads l d).real = loadsReal (l.map Layer.real) d.real := by
  induction l with
  | nil => simp [loads, loadsReal, Pair.zero, Pair.real, V3.zero, V3.map]
  | cons L l ih =>
    simp only [loads, loadsReal, List.map_cons, List.foldr_cons] at ih ⊢
    rw [Pair.real_addMul, ih, plyLoads_real, Rat.cast_one]

theorem Pair.ext' {F : Type*} {a b : Pair F} (h : ∀ i < 6, a.get i = b.get i) : a = b := by
  obtain ⟨⟨a0, a1, a2⟩, a3, a4, a5⟩ := a
  obtain ⟨⟨b0, b1, b2⟩, b3, b4, b5⟩ := b
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  simp only [Pair.get] at h0 h1 h2 h3 h4 h5
  simp [*]

theorem plyLoadsReal_addMul (L : Layer ℝ) (a : Pair ℝ) (c : ℝ) (b : Pair ℝ) :
    plyLoadsReal L (a.addMul c b) = (plyLoadsReal L a).addMul c (plyLoadsReal L b) := by
  rw [plyLoadsReal_eq, plyLoadsReal_eq, plyLoadsReal_eq]
  simp only [Pair.addMul, L.stress_addMul, L.turn_addMul, Prod.mk.injEq]
  constructor <;> apply V3.ext' <;> simp only [V3.addMul, V3.zero] <;> ring

theorem loadsReal_addMul (l : List (Layer ℝ)) (a : Pair ℝ) (c : ℝ) (b : Pair ℝ) :
    loadsReal l (a.addMul c b) = (loadsReal l a).addMul c (loadsReal l b) := by
  induction l with
  | nil =>
    simp only [loadsReal, List.foldr_nil, Pair.addMul, Pair.zero, V3.addMul, V3.zero]
    simp
  | cons L l ih =>
    simp only [loadsReal, List.foldr_cons] at ih ⊢
    rw [ih, plyLoadsReal_addMul]
    simp only [Pair.addMul, Prod.mk.injEq]
    constructor <;> apply V3.ext' <;> simp only [V3.addMul] <;> ring

theorem loadsReal_zero (l : List (Layer ℝ)) : loadsReal l Pair.zero = Pair.zero := by
  have h := loadsReal_addMul l Pair.zero 0 Pair.zero
  have e : (Pair.zero : Pair ℝ).addMul 0 Pair.zero = Pair.zero := by
    simp [Pair.addMul, Pair.zero, V3.addMul, V3.zero]
  have h2 := loadsReal_addMul l Pair.zero (-1) Pair.zero
  have e2 : (Pair.zero : Pair ℝ).addMul (-1) Pair.zero = Pair.zero := by
    simp [Pair.addMul, Pair.zero, V3.addMul, V3.zero]
  rw [e2] at h2
  rw [h2]
  simp only [Pair.addMul, Pair.zero, Prod.mk.injEq]
  constructor <;> apply V3.ext' <;> simp only [V3.addMul, V3.zero] <;> ring

theorem same_iff (a b : Pair ℚ) : same a b = true ↔ a = b := by
  obtain ⟨⟨a0, a1, a2⟩, a3, a4, a5⟩ := a
  obtain ⟨⟨b0, b1, b2⟩, b3, b4, b5⟩ := b
  simp [same, and_assoc]

/-- The combination of columns over the reals. -/
theorem comb_real (C : ℕ → Pair ℚ) (a : Pair ℚ) :
    (Pair.comb C a).real = Pair.comb (fun i => (C i).real) a.real := by
  simp only [Pair.comb, Pair.real_addMul]
  have h0 : (Pair.zero : Pair ℚ).real = Pair.zero := by
    simp [Pair.zero, Pair.real, V3.zero, V3.map]
  rw [h0]
  rfl

theorem comb_addMul (C : ℕ → Pair ℝ) (a : Pair ℝ) (c : ℝ) (b : Pair ℝ) :
    Pair.comb C (a.addMul c b) = (Pair.comb C a).addMul c (Pair.comb C b) := by
  simp only [Pair.comb, Pair.addMul, Pair.zero, Pair.get, Prod.mk.injEq]
  constructor <;> apply V3.ext' <;> simp only [V3.addMul, V3.zero] <;> ring

/-- Every pair is the combination of the units. -/
theorem comb_unit (a : Pair ℝ) : Pair.comb (fun i => (unit i).real) a = a := by
  refine Pair.ext' fun i hi => ?_
  interval_cases i <;>
    simp [Pair.comb, Pair.addMul, Pair.zero, Pair.get, V3.addMul, V3.zero, unit, Pair.of, Pair.real,
      V3.map]

theorem loadsReal_comb (l : List (Layer ℝ)) (C : ℕ → Pair ℝ) (a : Pair ℝ) :
    loadsReal l (Pair.comb C a) = Pair.comb (fun i => loadsReal l (C i)) a := by
  simp only [Pair.comb, loadsReal_addMul, loadsReal_zero]

theorem comb_comb (C D : ℕ → Pair ℝ) (a : Pair ℝ) :
    Pair.comb C (Pair.comb D a) = Pair.comb (fun i => Pair.comb C (D i)) a := by
  have h0 : Pair.comb C Pair.zero = Pair.zero := by
    simp only [Pair.comb, Pair.addMul, Pair.zero, Pair.get, Prod.mk.injEq]
    constructor <;> apply V3.ext' <;> simp only [V3.addMul, V3.zero] <;> ring
  conv_lhs => rw [show Pair.comb D a = (((((Pair.zero.addMul (a.get 0) (D 0)).addMul (a.get 1)
    (D 1)).addMul (a.get 2) (D 2)).addMul (a.get 3) (D 3)).addMul (a.get 4) (D 4)).addMul (a.get 5)
    (D 5) from rfl]
  simp only [comb_addMul, h0]
  rfl

theorem comb_congr {C D : ℕ → Pair ℝ} (h : ∀ i < 6, C i = D i) (a : Pair ℝ) :
    Pair.comb C a = Pair.comb D a := by
  simp only [Pair.comb]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)]

/-- **With columns that invert the stiffness, each load has exactly one deformation**: the sum of
the columns times the loads. -/
theorem balanced_iff {l : List (Layer ℚ)} {C : ℕ → Pair ℚ} (h : inverts l C = true)
    (d n : Pair ℝ) : Balanced l d n ↔ d = Pair.comb (fun i => (C i).real) n := by
  simp only [inverts, List.all_eq_true, List.mem_range, Bool.and_eq_true, same_iff] at h
  constructor
  · rintro rfl
    have h1 : ∀ i < 6, Pair.comb (fun j => (C j).real)
        (loadsReal (l.map Layer.real) (unit i).real) = (unit i).real := fun i hi => by
      rw [← loads_eq, ← comb_real, (h i hi).1]
    conv_rhs => rw [← comb_unit d, loadsReal_comb, comb_comb, comb_congr h1, comb_unit]
  · rintro rfl
    have h2 : ∀ i < 6, loadsReal (l.map Layer.real) (C i).real = (unit i).real := fun i hi => by
      rw [← loads_eq, (h i hi).2]
    rw [Balanced, loadsReal_comb, comb_congr h2, comb_unit]

/-! ### The criterion -/

/-- **The criterion over the reals**, for a stress along the fibres (`x`), across them (`y`) and in
shear (`s`). -/
def Crit.Holds (c : Crit) (S : Strength ℚ) (t : V3 ℝ) : Prop :=
  match c with
  | .maxStress => (-(S.xc : ℝ) ≤ t.x ∧ t.x ≤ S.xt) ∧ (-(S.yc : ℝ) ≤ t.y ∧ t.y ≤ S.yt) ∧ |t.s| ≤ S.s
  | .tsaiWu => (1 / (S.xt : ℝ) - 1 / S.xc) * t.x + (1 / (S.yt : ℝ) - 1 / S.yc) * t.y +
      t.x ^ 2 / (S.xt * S.xc) + t.y ^ 2 / (S.yt * S.yc) + t.s ^ 2 / (S.s : ℝ) ^ 2 +
        2 * S.f12 * (t.x * t.y) ≤ 1

/-- The point at the share `a` of the way from `t` to `s`. -/
def V3.mix (a : ℝ) (s t : V3 ℝ) : V3 ℝ :=
  ⟨a * s.x + (1 - a) * t.x, a * s.y + (1 - a) * t.y, a * s.s + (1 - a) * t.s⟩

/-- **The admissible stresses form a convex set**: between two of them every stress is
admissible. -/
theorem Crit.holds_mix {c : Crit} {S : Strength ℚ} (hv : c.Valid S) {a : ℝ} (h0 : 0 ≤ a)
    (h1 : a ≤ 1) {s t : V3 ℝ} (hs : c.Holds S s) (ht : c.Holds S t) :
    c.Holds S (V3.mix a s t) := by
  have h1' := sub_nonneg.mpr h1
  have up : ∀ {u v x : ℝ}, u ≤ x → v ≤ x → a * u + (1 - a) * v ≤ x := fun hu hv => by
    nlinarith [mul_le_mul_of_nonneg_left hu h0, mul_le_mul_of_nonneg_left hv h1']
  have lo : ∀ {u v x : ℝ}, x ≤ u → x ≤ v → x ≤ a * u + (1 - a) * v := fun hu hv => by
    nlinarith [mul_le_mul_of_nonneg_left hu h0, mul_le_mul_of_nonneg_left hv h1']
  cases c with
  | maxStress =>
    obtain ⟨a1, a2, a3⟩ := hs
    obtain ⟨b1, b2, b3⟩ := ht
    rw [abs_le] at a3 b3
    exact ⟨⟨lo a1.1 b1.1, up a1.2 b1.2⟩, ⟨lo a2.1 b2.1, up a2.2 b2.2⟩,
      abs_le.mpr ⟨lo a3.1 b3.1, up a3.2 b3.2⟩⟩
  | tsaiWu =>
    obtain ⟨⟨g1, g2, g3, g4, g5⟩, hf⟩ := hv
    have g1' : (0 : ℝ) < S.xt := by exact_mod_cast g1
    have g2' : (0 : ℝ) < S.xc := by exact_mod_cast g2
    have g3' : (0 : ℝ) < S.yt := by exact_mod_cast g3
    have g4' : (0 : ℝ) < S.yc := by exact_mod_cast g4
    have g5' : (0 : ℝ) < S.s := by exact_mod_cast g5
    have hf' : (S.f12 : ℝ) ^ 2 * (S.xt * S.xc) * (S.yt * S.yc) < 1 := by exact_mod_cast hf
    simp only [Holds] at hs ht ⊢
    set f := (S.f12 : ℝ)
    -- the quadratic part is not negative
    have hq : ∀ x y w : ℝ, 0 ≤ x ^ 2 / (S.xt * S.xc : ℝ) + y ^ 2 / (S.yt * S.yc : ℝ) +
        w ^ 2 / (S.s : ℝ) ^ 2 + 2 * f * (x * y) := by
      intro x y w
      set A := (S.xt * S.xc : ℝ) with hA
      set B := (S.yt * S.yc : ℝ) with hB
      have hA0 : 0 < A := mul_pos g1' g2'
      have hB0 : 0 < B := mul_pos g3' g4'
      have e : x ^ 2 / A + y ^ 2 / B + 2 * f * (x * y) =
          (x + f * A * y) ^ 2 / A + y ^ 2 * (1 - f ^ 2 * A * B) / B := by
        field_simp; ring
      have h2 : 0 ≤ x ^ 2 / A + y ^ 2 / B + 2 * f * (x * y) := by
        rw [e]
        exact add_nonneg (div_nonneg (sq_nonneg _) hA0.le)
          (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hB0.le)
      have h3 : 0 ≤ w ^ 2 / (S.s : ℝ) ^ 2 := by positivity
      linarith
    have key := mul_nonneg (mul_nonneg h0 h1') (hq (s.x - t.x) (s.y - t.y) (s.s - t.s))
    have hu := up hs ht
    refine le_trans (le_of_eq ?_) (le_trans (sub_le_self _ key) hu)
    simp only [V3.mix]
    ring

/-- A value of at most 1 is the criterion. -/
theorem Crit.holds_of_value {c : Crit} {S : Strength ℚ} (hv : c.Valid S) {t : V3 ℚ}
    (h : c.value S t ≤ 1) : c.Holds S (t.map (Rat.cast ·)) := by
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, _⟩ := hv
  cases c with
  | maxStress =>
    simp only [value, max_le_iff, div_le_iff₀ g1, div_le_iff₀ g2, div_le_iff₀ g3, div_le_iff₀ g4,
      div_le_iff₀ g5, one_mul] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
    have k1 : (t.x : ℝ) ≤ S.xt := by exact_mod_cast h1
    have k2 : -(S.xc : ℝ) ≤ t.x := by exact_mod_cast neg_le.mp h2
    have k3 : (t.y : ℝ) ≤ S.yt := by exact_mod_cast h3
    have k4 : -(S.yc : ℝ) ≤ t.y := by exact_mod_cast neg_le.mp h4
    have k5 : (t.s : ℝ) ≤ S.s := by exact_mod_cast h5
    have k6 : -(S.s : ℝ) ≤ t.s := by exact_mod_cast neg_le.mp h6
    exact ⟨⟨k2, k1⟩, ⟨k4, k3⟩, abs_le.mpr ⟨k6, k5⟩⟩
  | tsaiWu =>
    have h' : ((value .tsaiWu S t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h
    refine le_trans (le_of_eq ?_) h'
    simp only [value, V3.map]
    push_cast
    ring

/-! ### Every load in the ranges -/

/-- `s` plus each direction times its number `f i`. -/
def sumOf : V3 ℝ → List (V3 ℚ × Interval ℚ) → (ℕ → ℝ) → V3 ℝ
  | s, [], _ => s
  | s, (d, _) :: t, f => sumOf (s.addMul (f 0) (d.map (Rat.cast ·))) t (fun i => f (i + 1))

theorem sumOf_mix (a : ℝ) (l : List (V3 ℚ × Interval ℚ)) : ∀ (s t : V3 ℝ) (f : ℕ → ℝ),
    sumOf (V3.mix a s t) l f = V3.mix a (sumOf s l f) (sumOf t l f) := by
  induction l with
  | nil => intro s t f; rfl
  | cons x l ih =>
    intro s t f
    simp only [sumOf]
    rw [← ih]
    congr 1
    apply V3.ext' <;> simp only [V3.addMul, V3.mix] <;> ring

/-- **The ends of the ranges decide.** -/
theorem holds_sumOf {c : Crit} {S : Strength ℚ} (hv : c.Valid S) (l : List (V3 ℚ × Interval ℚ)) :
    ∀ (s : V3 ℚ), (peakOver (c.value S) s l).1 ≤ 1 → ∀ f : ℕ → ℝ,
      (∀ i (h : i < l.length), (l[i].2.lo : ℝ) ≤ f i ∧ f i ≤ l[i].2.hi) →
        c.Holds S (sumOf (s.map (Rat.cast ·)) l f) := by
  induction l with
  | nil => intro s h f _; exact Crit.holds_of_value hv h
  | cons x l ih =>
    intro s h f hf
    obtain ⟨d, I⟩ := x
    have hf0 : (I.lo : ℝ) ≤ f 0 ∧ f 0 ≤ I.hi := hf 0 (Nat.succ_pos _)
    have hf' : ∀ i (h : i < l.length), (l[i].2.lo : ℝ) ≤ f (i + 1) ∧ f (i + 1) ≤ l[i].2.hi :=
      fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)
    rw [peakOver] at h
    dsimp only at h
    have r1 : (peakOver (c.value S) (s.addMul I.lo d) l).1 ≤ 1 := by
      split at h
      · exact h
      · split at h
        · rename_i hlt; exact hlt.le.trans h
        · exact h
    have a1 := ih _ r1 _ hf'
    rw [V3.cast_addMul] at a1
    by_cases he : I.lo = I.hi
    · have : f 0 = I.lo := le_antisymm (by rw [he]; exact hf0.2) hf0.1
      rw [← this] at a1
      exact a1
    · have r2 : (peakOver (c.value S) (s.addMul I.hi d) l).1 ≤ 1 := by
        rw [ite_eq_right he] at h
        split at h
        · exact h
        · rename_i hlt; exact (not_lt.mp hlt).trans h
      have a2 := ih _ r2 _ hf'
      rw [V3.cast_addMul] at a2
      have hpos : (0 : ℝ) < I.hi - I.lo := by
        have : (I.lo : ℝ) ≠ I.hi := by exact_mod_cast he
        exact sub_pos.mpr (lt_of_le_of_ne (hf0.1.trans hf0.2) this)
      set θ : ℝ := (I.hi - f 0) / (I.hi - I.lo) with hθ
      have t0 : 0 ≤ θ := div_nonneg (by linarith [hf0.2]) hpos.le
      have t1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith [hf0.1])
      have := Crit.holds_mix hv t0 t1 a1 a2
      rw [← sumOf_mix] at this
      have ht : θ * I.lo + (1 - θ) * I.hi = f 0 := by rw [hθ]; field_simp; ring
      have hm : V3.mix θ ((s.map (Rat.cast · : ℚ → ℝ)).addMul (I.lo : ℝ) (d.map (Rat.cast ·)))
          ((s.map (Rat.cast · : ℚ → ℝ)).addMul (I.hi : ℝ) (d.map (Rat.cast ·))) =
          (s.map (Rat.cast · : ℚ → ℝ)).addMul (f 0) (d.map (Rat.cast ·)) := by
        rw [← ht]
        apply V3.ext' <;> simp only [V3.addMul, V3.mix] <;> ring
      rw [hm] at this
      exact this

namespace Data

variable {d : Data}

/-- The loads `n` are in their ranges. -/
def InRange (d : Data) (n : Pair ℝ) : Prop :=
  ∀ i < 6, ((d.load.get i).lo : ℝ) ≤ n.get i ∧ n.get i ≤ (d.load.get i).hi

theorem stress_face (p : Layer ℚ) (z : ℚ) (n : Pair ℝ) :
    sumOf ((V3.zero : V3 ℚ).map (Rat.cast ·)) (d.dirs p z) n.get =
      p.real.stress (at_ (Pair.comb (fun i => (d.column i).real) n) z) := by
  have h0 : at_ (Pair.zero : Pair ℝ) (z : ℝ) = V3.zero := by
    apply V3.ext' <;> simp [at_, Pair.zero, V3.addMul, V3.zero]
  have h1 : p.real.stress (V3.zero : V3 ℝ) = V3.zero := by
    apply V3.ext' <;> simp [Layer.stress, Layer.strain, V3.zero]
  have h2 : ∀ i, (p.stress (at_ (d.column i) z)).map (Rat.cast · : ℚ → ℝ) =
      p.real.stress (at_ (d.column i).real (z : ℝ)) := fun i => by
    rw [p.cast_stress, at_, V3.cast_addMul]; rfl
  have h3 : (V3.zero : V3 ℚ).map (Rat.cast · : ℚ → ℝ) = V3.zero := by simp [V3.zero, V3.map]
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  simp only [dirs, hr, List.map_cons, List.map_nil, sumOf, Pair.comb, at_addMul,
    Layer.stress_addMul, h0, h1, h2, h3]

/-- **Every ply holds, at every height, for every load in its range**: whatever loads in the ranges,
and whatever deformation in balance with them, the stress of each ply along its fibres meets the
criterion at every height of the ply. -/
theorem holds (h : d.Check) {n e : Pair ℝ} (hn : d.InRange n) (he : Balanced d.layers e n)
    {p : Layer ℚ × Strength ℚ} (hp : p ∈ d.plies) {z : ℝ} (h1 : (p.1.z1 : ℝ) ≤ z)
    (h2 : z ≤ p.1.z2) : d.crit.Holds p.2 (p.1.real.stress (at_ e z)) := by
  obtain ⟨_, hply, _, _, hinv, hpk⟩ := h
  obtain ⟨_, _, _, _, _, hz, hv⟩ := hply p hp
  rw [balanced_iff hinv] at he
  have hr : ∀ z : ℚ, ∀ i (h : i < (d.dirs p.1 z).length),
      ((d.dirs p.1 z)[i].2.lo : ℝ) ≤ n.get i ∧ n.get i ≤ (d.dirs p.1 z)[i].2.hi := by
    intro z i hi
    have hi6 : i < 6 := by simpa [dirs] using hi
    simpa [dirs] using hn i hi6
  have a1 := holds_sumOf hv _ _ (hpk p hp).1 _ (hr p.1.z1)
  have a2 := holds_sumOf hv _ _ (hpk p hp).2 _ (hr p.1.z2)
  rw [stress_face, ← he] at a1 a2
  have hpos : (0 : ℝ) < p.1.z2 - p.1.z1 := by exact_mod_cast sub_pos.mpr hz
  set θ : ℝ := (p.1.z2 - z) / (p.1.z2 - p.1.z1) with hθ
  have t0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
  have t1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have := Crit.holds_mix hv t0 t1 a1 a2
  have hzz : θ * p.1.z1 + (1 - θ) * p.1.z2 = z := by rw [hθ]; field_simp; ring
  have hm : V3.mix θ (p.1.real.stress (at_ e (p.1.z1 : ℝ))) (p.1.real.stress (at_ e (p.1.z2 : ℝ))) =
      p.1.real.stress (at_ e z) := by
    rw [← hzz]
    simp only [at_, Layer.stress_addMul]
    apply V3.ext' <;> simp only [V3.addMul, V3.mix] <;> ring
  rwa [hm] at this

/-- **Each load has exactly one deformation in balance with it.** -/
theorem exists_unique_balanced (h : d.Check) (n : Pair ℝ) : ∃! e, Balanced d.layers e n :=
  ⟨_, (balanced_iff h.2.2.2.2.1 _ n).mpr rfl, fun _ he => (balanced_iff h.2.2.2.2.1 _ n).mp he⟩

/-- Some loads are in the ranges. -/
theorem exists_inRange (h : d.Check) : ∃ n, d.InRange n := by
  refine ⟨Pair.of fun i => ((d.load.get i).lo : ℝ), fun i hi => ?_⟩
  have hle := h.2.2.2.1 i (List.mem_range.mpr hi)
  have hle' : ((d.load.get i).lo : ℝ) ≤ (d.load.get i).hi := by exact_mod_cast hle
  have e : (Pair.of fun i => ((d.load.get i).lo : ℝ)).get i = (d.load.get i).lo := by
    interval_cases i <;> rfl
  rw [e]
  exact ⟨le_rfl, hle'⟩

end Data

end Laminate

end Englib
