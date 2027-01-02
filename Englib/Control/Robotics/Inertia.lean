/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Inertia.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Mass and inertia of a link: can a real body have them?

A mass, a centre of mass and an inertia matrix belong to some body exactly when the second moments
of the mass are positive semidefinite. A second test asks whether the mass can lie within a box.

## Main definitions

* `IsBody`: some masses at points have a given mass, centre and inertia matrix.

## Main statements

* `exists_body_iff`: for a positive mass, `Sym3.psd` of the second moments holds **if and only if**
  such masses exist.
* `inBox_of_isBody`: masses within a box pass `inBox`; so a refusal shows that no body within the
  box has these values.

## Limits

The values can be those of a real body and still be wrong for this link. `inBox` is necessary, not
sufficient: it looks at one axis at a time.

## References

* P. M. Wensing, S. Kim, J.-J. E. Slotine, *Linear matrix inequalities for physically consistent
  inertial parameter identification*, IEEE Robotics and Automation Letters 3 (2018),
  <https://arxiv.org/abs/1701.04395>.

## Tags

robot, inertia, mass, centre of mass, URDF, physical consistency

## Summary

- Contents: mass, centre and inertia matrix of a robot link
- Results: a real body can have them exactly when the test passes; masses within a box

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

namespace Englib.Robot

/-- The sum of `f` over the masses, weighted by the mass. -/
def total (L : List (ℝ × V3 ℝ)) (f : V3 ℝ → ℝ) : ℝ := (L.map fun p => p.1 * f p.2).sum

/-- **The masses `L` have the mass `m`, the centre `c` and the inertia matrix `I` about it.** -/
structure IsBody (L : List (ℝ × V3 ℝ)) (m : ℚ) (c : V3 ℚ) (I : Sym3) : Prop where
  /-- No mass is negative. -/
  nonneg : ∀ p ∈ L, 0 ≤ p.1
  /-- The mass. -/
  mass : total L (fun _ => 1) = m
  /-- The centre, first coordinate. -/
  cx : total L (fun p => p.x - c.x) = 0
  /-- The centre, second coordinate. -/
  cy : total L (fun p => p.y - c.y) = 0
  /-- The centre, third coordinate. -/
  cz : total L (fun p => p.z - c.z) = 0
  /-- Moment of inertia about the first axis. -/
  xx : total L (fun p => (p.y - c.y) ^ 2 + (p.z - c.z) ^ 2) = I.xx
  /-- Moment of inertia about the second axis. -/
  yy : total L (fun p => (p.x - c.x) ^ 2 + (p.z - c.z) ^ 2) = I.yy
  /-- Moment of inertia about the third axis. -/
  zz : total L (fun p => (p.x - c.x) ^ 2 + (p.y - c.y) ^ 2) = I.zz
  /-- Product of inertia. -/
  xy : total L (fun p => -((p.x - c.x) * (p.y - c.y))) = I.xy
  /-- Product of inertia. -/
  xz : total L (fun p => -((p.x - c.x) * (p.z - c.z))) = I.xz
  /-- Product of inertia. -/
  yz : total L (fun p => -((p.y - c.y) * (p.z - c.z))) = I.yz

/-- The quadratic form of a symmetric matrix. -/
def Sym3.form (S : Sym3) (x y z : ℚ) : ℚ :=
  S.xx * x ^ 2 + S.yy * y ^ 2 + S.zz * z ^ 2 + 2 * (S.xy * x * y + S.xz * x * z + S.yz * y * z)

lemma total_add (L : List (ℝ × V3 ℝ)) (f g : V3 ℝ → ℝ) :
    total L (fun p => f p + g p) = total L f + total L g := by
  simp [total, mul_add, List.sum_map_add]

lemma total_mul (L : List (ℝ × V3 ℝ)) (a : ℝ) (f : V3 ℝ → ℝ) :
    total L (fun p => a * f p) = a * total L f := by
  rw [total, total, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun p _ => by ring

lemma total_nonneg {L : List (ℝ × V3 ℝ)} (hL : ∀ p ∈ L, 0 ≤ p.1) {f : V3 ℝ → ℝ}
    (hf : ∀ p ∈ L, 0 ≤ f p.2) : 0 ≤ total L f :=
  List.sum_nonneg fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (hL p hp) (hf p hp)

/-- A quadratic `a t² + 2 b t + c ≥ 0` for all `t`, with `a = 0`, has `b = 0`. -/
lemma cross_zero {b c : ℚ} (h : ∀ t : ℚ, 0 ≤ 2 * b * t + c) : b = 0 := by
  by_contra hb
  have := h (-(c + 1) / (2 * b))
  rw [mul_div_cancel₀ _ (by positivity)] at this
  linarith

lemma psd2_of_form {a b c : ℚ} (h : ∀ y z : ℚ, 0 ≤ a * y ^ 2 + 2 * b * y * z + c * z ^ 2) :
    psd2 a b c = true := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  have hb : b * b ≤ a * c := by
    rcases ha.eq_or_lt with h0 | h0
    · have : b = 0 := cross_zero (c := c) fun t => by have := h t 1; rw [← h0] at this; linarith
      simp [this, ← h0]
    · have := h (-b) a
      have h2 : 0 ≤ a * (a * c - b * b) := by nlinarith
      linarith [nonneg_of_mul_nonneg_right h2 h0]
  simp [psd2, ha, hc, hb]

/-- **The test accepts every matrix whose quadratic form is never negative.** -/
theorem psd_of_form {S : Sym3} (h : ∀ x y z : ℚ, 0 ≤ S.form x y z) : S.psd = true := by
  have hx : 0 ≤ S.xx := by simpa [Sym3.form] using h 1 0 0
  unfold Sym3.psd
  split_ifs with h0
  · have hy : S.xy = 0 := cross_zero (c := S.yy) fun t => by
      have := h t 1 0; simp only [Sym3.form, h0] at this; linarith
    have hz : S.xz = 0 := cross_zero (c := S.zz) fun t => by
      have := h t 0 1; simp only [Sym3.form, h0] at this; linarith
    have := psd2_of_form (a := S.yy) (b := S.yz) (c := S.zz) fun y z => by
      have := h 0 y z; simp only [Sym3.form] at this; linarith
    simp [hy, hz, this]
  · have hp : 0 < S.xx := lt_of_le_of_ne hx (Ne.symm h0)
    have := psd2_of_form (a := S.yy - S.xy * S.xy / S.xx) (b := S.yz - S.xy * S.xz / S.xx)
      (c := S.zz - S.xz * S.xz / S.xx) fun y z => by
        refine (h (-(S.xy * y + S.xz * z) / S.xx) y z).trans_eq ?_
        simp only [Sym3.form]
        field_simp
        ring
    simp [hp, this]

/-- Two equal masses on both sides of the centre, along `v`, that add `v vᵀ` to the second
moments. -/
noncomputable def twins (m : ℝ) (c v : V3 ℝ) : List (ℝ × V3 ℝ) :=
  let s := √(3 / m)
  [(m / 6, ⟨c.x + s * v.x, c.y + s * v.y, c.z + s * v.z⟩),
    (m / 6, ⟨c.x - s * v.x, c.y - s * v.y, c.z - s * v.z⟩)]

/-- **A mass and second moments that are a sum of three squares belong to six masses.** -/
theorem isBody_of_squares {m : ℚ} (hm : 0 < m) (c : V3 ℚ) {I : Sym3} {u v w : V3 ℝ}
    (xx : u.x ^ 2 + v.x ^ 2 + w.x ^ 2 = (I.spread.xx : ℝ))
    (yy : u.y ^ 2 + v.y ^ 2 + w.y ^ 2 = (I.spread.yy : ℝ))
    (zz : u.z ^ 2 + v.z ^ 2 + w.z ^ 2 = (I.spread.zz : ℝ))
    (xy : u.x * u.y + v.x * v.y + w.x * w.y = (I.spread.xy : ℝ))
    (xz : u.x * u.z + v.x * v.z + w.x * w.z = (I.spread.xz : ℝ))
    (yz : u.y * u.z + v.y * v.z + w.y * w.z = (I.spread.yz : ℝ)) :
    IsBody (twins m ⟨c.x, c.y, c.z⟩ u ++ twins m ⟨c.x, c.y, c.z⟩ v ++ twins m ⟨c.x, c.y, c.z⟩ w)
      m c I := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : (m : ℝ) * √(3 / m) ^ 2 = 3 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  simp only [Sym3.spread, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_neg,
    Rat.cast_ofNat] at xx yy zz xy xz yz
  constructor
  · intro p hp
    simp only [twins, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
  all_goals
    simp only [total, twins, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
  · ring
  · ring
  · ring
  · ring
  · linear_combination ((u.y ^ 2 + v.y ^ 2 + w.y ^ 2 + u.z ^ 2 + v.z ^ 2 + w.z ^ 2) / 3) * hs +
      yy + zz
  · linear_combination ((u.x ^ 2 + v.x ^ 2 + w.x ^ 2 + u.z ^ 2 + v.z ^ 2 + w.z ^ 2) / 3) * hs +
      xx + zz
  · linear_combination ((u.x ^ 2 + v.x ^ 2 + w.x ^ 2 + u.y ^ 2 + v.y ^ 2 + w.y ^ 2) / 3) * hs +
      xx + yy
  · linear_combination (-(u.x * u.y + v.x * v.y + w.x * w.y) / 3) * hs - xy
  · linear_combination (-(u.x * u.z + v.x * v.z + w.x * w.z) / 3) * hs - xz
  · linear_combination (-(u.y * u.z + v.y * v.z + w.y * w.z) / 3) * hs - yz

/-- A 2 by 2 matrix that passes is a sum of two squares. -/
lemma squares2 {a b c : ℚ} (h : psd2 a b c = true) :
    ∃ p q r : ℝ, p ^ 2 = a ∧ p * q = b ∧ q ^ 2 + r ^ 2 = c := by
  simp only [psd2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hc⟩, hb⟩ := h
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hb' : (b : ℝ) * b ≤ a * c := by exact_mod_cast hb
  rcases ha'.eq_or_lt with h0 | h0
  · refine ⟨0, 0, √c, by simpa using h0, ?_, by rw [Real.sq_sqrt hc']; ring⟩
    rw [← h0, zero_mul] at hb'
    simpa using (mul_self_eq_zero.1 (le_antisymm hb' (mul_self_nonneg _))).symm
  · have hs : √(a : ℝ) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have hr : 0 ≤ (c : ℝ) - b * b / a := by
      rw [sub_nonneg, div_le_iff₀ h0]; linarith
    refine ⟨√a, b / √a, √(c - b * b / a), Real.sq_sqrt ha', by field_simp, ?_⟩
    rw [Real.sq_sqrt hr, div_pow, Real.sq_sqrt ha']
    ring

/-- **A mass, a centre and an inertia matrix belong to some body exactly when the test passes.** -/
theorem exists_body_iff {m : ℚ} (hm : 0 < m) (c : V3 ℚ) (I : Sym3) :
    (∃ L, IsBody L m c I) ↔ I.spread.psd = true := by
  constructor
  · rintro ⟨L, h⟩
    refine psd_of_form fun x y z => ?_
    have h0 : 0 ≤ total L fun p =>
        (x * (p.x - c.x) + y * (p.y - c.y) + z * (p.z - c.z)) ^ 2 :=
      total_nonneg h.nonneg fun p _ => sq_nonneg _
    have e : (total L fun p => (x * (p.x - c.x) + y * (p.y - c.y) + z * (p.z - c.z)) ^ 2) =
        (I.spread.form x y z : ℝ) := by
      have e1 : (fun p : V3 ℝ => (x * (p.x - c.x) + y * (p.y - c.y) + z * (p.z - c.z)) ^ 2) =
          fun p => ((((((y : ℝ) ^ 2 + z ^ 2 - x ^ 2) / 2) * ((p.y - c.y) ^ 2 + (p.z - c.z) ^ 2) +
            (((x : ℝ) ^ 2 + z ^ 2 - y ^ 2) / 2) * ((p.x - c.x) ^ 2 + (p.z - c.z) ^ 2)) +
            (((x : ℝ) ^ 2 + y ^ 2 - z ^ 2) / 2) * ((p.x - c.x) ^ 2 + (p.y - c.y) ^ 2)) +
            (-2 * x * y) * (-((p.x - c.x) * (p.y - c.y)))) +
            ((-2 * x * z) * (-((p.x - c.x) * (p.z - c.z))) +
            (-2 * y * z) * (-((p.y - c.y) * (p.z - c.z)))) := by
        funext p; ring
      rw [e1]
      simp only [total_add, total_mul, h.xx, h.yy, h.zz, h.xy, h.xz, h.yz]
      simp only [Sym3.form, Sym3.spread]
      push_cast
      ring
    rw [e] at h0
    exact_mod_cast h0
  · intro h
    unfold Sym3.psd at h
    split_ifs at h with h0
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hy, hz⟩, h⟩ := h
      obtain ⟨p, q, r, h1, h2, h3⟩ := squares2 h
      exact ⟨_, isBody_of_squares hm c (u := ⟨0, 0, 0⟩) (v := ⟨0, p, q⟩) (w := ⟨0, 0, r⟩)
        (by simp [h0]) (by simpa using h1) (by simpa using h3) (by simp [hy]) (by simp [hz])
        (by simpa using h2)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hp, h⟩ := h
      obtain ⟨p, q, r, h1, h2, h3⟩ := squares2 h
      have hp' : (0 : ℝ) < I.spread.xx := by exact_mod_cast hp
      have hs : √(I.spread.xx : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
      have hq := Real.sq_sqrt hp'.le
      push_cast at h1 h2 h3
      refine ⟨_, isBody_of_squares hm c
        (u := ⟨√I.spread.xx, I.spread.xy / √I.spread.xx, I.spread.xz / √I.spread.xx⟩)
        (v := ⟨0, p, q⟩) (w := ⟨0, 0, r⟩) (by simp [hq]) ?_ ?_ (by field_simp; ring)
        (by field_simp; ring) ?_⟩
      · rw [div_pow, hq]; linear_combination h1
      · rw [div_pow, hq]; linear_combination h3
      · rw [div_mul_div_comm, ← sq, hq]; linear_combination h2

/-- Along one axis, masses between `low` and `high` pass the test. -/
lemma inRange_of_total {L : List (ℝ × V3 ℝ)} (hL : ∀ p ∈ L, 0 ≤ p.1) {m c s low high : ℚ}
    (hm : 0 < m) {f : V3 ℝ → ℝ} (h1 : total L (fun _ => 1) = m)
    (hc : total L (fun p => f p - c) = 0) (hs : total L (fun p => (f p - c) ^ 2) = s)
    (hf : ∀ p ∈ L, low ≤ f p.2 ∧ f p.2 ≤ high) : inRange m c s low high = true := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have a := total_nonneg hL (f := fun p => f p - low) fun p hp => by linarith [(hf p hp).1]
  have b := total_nonneg hL (f := fun p => high - f p) fun p hp => by linarith [(hf p hp).2]
  have d := total_nonneg hL (f := fun p => (f p - low) * (high - f p)) fun p hp =>
    mul_nonneg (by linarith [(hf p hp).1]) (by linarith [(hf p hp).2])
  have ea : (fun p : V3 ℝ => f p - low) = fun p => (f p - c) + ((c : ℝ) - low) * 1 := by
    funext p; ring
  have eb : (fun p : V3 ℝ => (high : ℝ) - f p) =
      fun p => (-1) * (f p - c) + ((high : ℝ) - c) * 1 := by
    funext p; ring
  have ed : (fun p : V3 ℝ => (f p - low) * ((high : ℝ) - f p)) =
      fun p => (((high : ℝ) - c - (c - low)) * (f p - c) + (-1) * (f p - c) ^ 2) +
        (((c : ℝ) - low) * (high - c)) * 1 := by
    funext p; ring
  rw [ea, total_add, total_mul, hc, h1, zero_add] at a
  rw [eb, total_add, total_mul, total_mul, hc, h1, mul_zero, zero_add] at b
  rw [ed, total_add, total_add, total_mul, total_mul, total_mul, hc, h1, hs] at d
  have a' : (low : ℝ) ≤ c := by linarith [nonneg_of_mul_nonneg_left a hm']
  have b' : (c : ℝ) ≤ high := by linarith [nonneg_of_mul_nonneg_left b hm']
  have d' : (s : ℝ) ≤ m * ((c - low) * (high - c)) := by linarith
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by exact_mod_cast a', by exact_mod_cast b'⟩, by exact_mod_cast d'⟩

/-- **Masses within a box pass the test of the box**: when it fails, no body within the box has
this mass, centre and inertia. -/
theorem inBox_of_isBody {L : List (ℝ × V3 ℝ)} {m : ℚ} {c : V3 ℚ} {I : Sym3} (hm : 0 < m)
    (h : IsBody L m c I) {low high : V3 ℚ}
    (hL : ∀ p ∈ L, ((low.x : ℝ) ≤ p.2.x ∧ p.2.x ≤ high.x) ∧
      ((low.y : ℝ) ≤ p.2.y ∧ p.2.y ≤ high.y) ∧ ((low.z : ℝ) ≤ p.2.z ∧ p.2.z ≤ high.z)) :
    inBox m c I.spread low high = true := by
  simp only [inBox, Bool.and_eq_true]
  refine ⟨⟨inRange_of_total h.nonneg hm (f := V3.x) h.mass h.cx ?_ fun p hp => (hL p hp).1,
    inRange_of_total h.nonneg hm (f := V3.y) h.mass h.cy ?_ fun p hp => (hL p hp).2.1⟩,
    inRange_of_total h.nonneg hm (f := V3.z) h.mass h.cz ?_ fun p hp => (hL p hp).2.2⟩
  all_goals
    have h1 := h.xx
    have h2 := h.yy
    have h3 := h.zz
    rw [total_add] at h1 h2 h3
    simp only [Sym3.spread]
    push_cast
    linarith

end Englib.Robot
