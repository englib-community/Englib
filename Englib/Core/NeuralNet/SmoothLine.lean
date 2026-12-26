/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph
public import Englib.Core.NeuralNet.SmoothLine.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Lines below and above the sigmoid and tanh

The sigmoid `σ` is convex on `z ≤ 0` and concave on `z ≥ 0`. On an interval, a line lies below it as
soon as it does at a few points: under a tangent on the convex side, and at the ends on the concave
side. `sigConst` computes, from bounds of `e^x`, a constant for **any** slope, so the choice of the
slope needs no proof. The lines above, and those of tanh, follow by symmetry.

## Main statements

* `SmoothLine.sigConst_le`: `s z + sigConst s t l u ≤ σ(z)` on `[l, u]`, whatever `s` and `t`.
* `SmoothLine.sigLines_mem`, `SmoothLine.tanhLines_mem`: **the sigmoid and tanh lie between their
  lines** on `[l, u]`.

## Tags

sigmoid, hyperbolic tangent, linear relaxation, neural network

## Summary

- Contents: lines below and above the sigmoid and tanh on an interval, from bounds of the
  exponential
- Results: **the functions lie between the lines, at every real point of the interval**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace SmoothLine

open Set

lemma sigR_eq : sigR = Real.sigmoid := by
  funext x; simp [sigR, Real.sigmoid_def]

lemma sigR_neg (x : ℝ) : sigR (-x) = 1 - sigR x := by rw [sigR_eq]; exact Real.sigmoid_neg x

lemma sigR_zero : sigR 0 = 1 / 2 := by rw [sigR_eq, Real.sigmoid_zero]; norm_num

lemma sigR_mono {x y : ℝ} (h : x ≤ y) : sigR x ≤ sigR y := by rw [sigR_eq]; exact Real.sigmoid_le h

lemma sigR_le_half {x : ℝ} (h : x ≤ 0) : sigR x ≤ 1 / 2 := sigR_zero ▸ sigR_mono h

/-- **The sigmoid is convex where its argument is at most 0.** -/
lemma convexOn_sigR : ConvexOn ℝ (Iic 0) sigR := by
  rw [sigR_eq]
  refine MonotoneOn.convexOn_of_deriv (convex_Iic 0) continuous_sigmoid.continuousOn
    differentiable_sigmoid.differentiableOn ?_
  rw [Real.deriv_sigmoid, interior_Iic]
  intro x hx y hy hxy
  have h1 := Real.sigmoid_le hxy
  have h2 : Real.sigmoid y ≤ 1 / 2 := by
    have := sigR_le_half (mem_Iio.1 hy).le
    rwa [sigR_eq] at this
  change Real.sigmoid x * (1 - Real.sigmoid x) ≤ Real.sigmoid y * (1 - Real.sigmoid y)
  nlinarith

/-- A tangent on the convex side lies below. -/
lemma tangent_le {t z : ℝ} (ht : t ≤ 0) (hz : z ≤ 0) :
    sigR t + sigR t * (1 - sigR t) * (z - t) ≤ sigR z := by
  have hd : HasDerivAt sigR (sigR t * (1 - sigR t)) t := by
    rw [sigR_eq]; exact Real.hasDerivAt_sigmoid t
  rcases lt_trichotomy t z with h | rfl | h
  · have := convexOn_sigR.le_slope_of_hasDerivAt ht hz h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := convexOn_sigR.slope_le_of_hasDerivAt hz ht h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- A linear function on an interval is at least its lesser value at the ends. -/
lemma linear_ge {m n l u z k : ℝ} (h1 : l ≤ z) (h2 : z ≤ u) (hl : k ≤ m * l + n)
    (hu : k ≤ m * u + n) : k ≤ m * z + n := by
  rcases le_total 0 m with hm | hm
  · linarith [mul_le_mul_of_nonneg_left h1 hm]
  · linarith [mul_le_mul_of_nonpos_left h2 hm]

/-- Where the argument is at least 0, the sigmoid is above a line that is below it at the ends. -/
lemma concave_ge {l u z s k : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ z) (h2 : z ≤ u) (hl : k ≤ sigR l - s * l)
    (hu : k ≤ sigR u - s * u) : s * z + k ≤ sigR z := by
  rcases h1.lt_or_eq with h1 | rfl
  · -- `z = (1 - a) l + a u`, on the convex side of `-z`
    have hlu : 0 < u - l := by linarith
    have hc := convexOn_sigR.2 (show -l ∈ Iic (0 : ℝ) by simpa using h0)
      (show -u ∈ Iic (0 : ℝ) by simp; linarith)
      (show (0 : ℝ) ≤ (u - z) / (u - l) from div_nonneg (by linarith) hlu.le)
      (show (0 : ℝ) ≤ (z - l) / (u - l) from div_nonneg (by linarith) hlu.le)
      (by rw [← add_div]; rw [div_eq_one_iff_eq hlu.ne']; ring)
    have e : (u - z) / (u - l) * -l + (z - l) / (u - l) * -u = -z := by field_simp; ring
    simp only [smul_eq_mul] at hc
    rw [e, sigR_neg, sigR_neg, sigR_neg] at hc
    set a := (u - z) / (u - l)
    set b := (z - l) / (u - l)
    have ha : 0 ≤ a := div_nonneg (by linarith) hlu.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hlu.le
    have hab : a + b = 1 := by
      simp only [a, b]; rw [← add_div, div_eq_one_iff_eq hlu.ne']; ring
    have m1 := mul_le_mul_of_nonneg_left hl ha
    have m2 := mul_le_mul_of_nonneg_left hu hb
    have ez : z = a * l + b * u := by linarith
    have ek : k = a * k + b * k := by rw [← add_mul, hab, one_mul]
    have es : s * z = a * (s * l) + b * (s * u) := by rw [ez]; ring
    nlinarith
  · linarith

lemma tangentAt_le {s t : ℚ} (ht : t ≤ 0) {l e : ℚ} (he : e ≤ 0) {z : ℝ} (h1 : (l : ℝ) ≤ z)
    (h2 : z ≤ e) :
    ((min (tangentAt s t l) (tangentAt s t e) : ℚ) : ℝ) + s * z ≤ sigR z := by
  have ht' : (t : ℝ) ≤ 0 := by exact_mod_cast ht
  have hz : z ≤ 0 := h2.trans (by exact_mod_cast he)
  have hT := tangent_le ht' hz
  have p1 := sigLo_le (a := t) (x := t) le_rfl
  have p2 := le_sigHi (b := t) (x := t) le_rfl
  have p0 : (0 : ℝ) ≤ sigLo t := by
    have : (0 : ℝ) ≤ expUp (-t) := (Real.exp_pos _).le.trans (le_expUp (-t))
    unfold sigLo; push_cast; positivity
  have ph := sigR_le_half ht'
  -- the slope of the tangent lies between the two computed ones
  have q1 : ((sigLo t * (1 - sigLo t) : ℚ) : ℝ) ≤ sigR t * (1 - sigR t) := by
    push_cast; nlinarith
  have q2 : sigR t * (1 - sigR t) ≤
      ((if sigHi t ≤ 1 / 2 then sigHi t * (1 - sigHi t) else 1 / 4 : ℚ) : ℝ) := by
    split_ifs with h
    · have h' : (sigHi t : ℝ) ≤ 1 / 2 := by
        have : ((sigHi t : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h
        simpa using this
      push_cast; nlinarith
    · push_cast; nlinarith [sq_nonneg (1 - 2 * sigR t)]
  unfold tangentAt
  dsimp only
  set P := sigLo t
  set Q1 := P * (1 - P)
  set Q2 := (if sigHi t ≤ 1 / 2 then sigHi t * (1 - sigHi t) else 1 / 4 : ℚ)
  have low : ∀ q : ℚ, (q = Q1 ∨ q = Q2) → ((min (P + min (Q1 * (l - t)) (Q2 * (l - t)) - s * l)
      (P + min (Q1 * (e - t)) (Q2 * (e - t)) - s * e) : ℚ) : ℝ) ≤
        ((q - s : ℚ) : ℝ) * z + ((P - q * t : ℚ) : ℝ) := by
    intro q hq
    have hmin : ∀ y : ℚ, min (Q1 * y) (Q2 * y) ≤ q * y := by
      rcases hq with rfl | rfl
      · exact fun y => min_le_left _ _
      · exact fun y => min_le_right _ _
    refine linear_ge h1 h2 ?_ ?_
    · have : min (P + min (Q1 * (l - t)) (Q2 * (l - t)) - s * l)
          (P + min (Q1 * (e - t)) (Q2 * (e - t)) - s * e) ≤ (q - s) * l + (P - q * t) :=
        (min_le_left _ _).trans (by linarith [hmin (l - t)])
      exact_mod_cast this
    · have : min (P + min (Q1 * (l - t)) (Q2 * (l - t)) - s * l)
          (P + min (Q1 * (e - t)) (Q2 * (e - t)) - s * e) ≤ (q - s) * e + (P - q * t) :=
        (min_le_right _ _).trans (by linarith [hmin (e - t)])
      exact_mod_cast this
  rcases le_total (t : ℝ) z with h | h
  · have h3 := low Q1 (Or.inl rfl)
    have h4 := mul_le_mul_of_nonneg_right q1 (sub_nonneg.2 h)
    push_cast at h3 h4 ⊢
    nlinarith
  · have h3 := low Q2 (Or.inr rfl)
    have h4 := mul_le_mul_of_nonpos_right q2 (sub_nonpos.2 h)
    push_cast at h3 h4 ⊢
    nlinarith

/-- **The line of slope `s` and constant `sigConst` is below the sigmoid** on `[l, u]`, whatever the
slope `s` and the point `t`. -/
theorem sigConst_le (s t : ℚ) {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (s : ℝ) * z + sigConst s t l u ≤ sigR z := by
  have hlow : ∀ e : ℚ, ((sigLo e - s * e : ℚ) : ℝ) ≤ sigR e - s * e := fun e => by
    have := sigLo_le (a := e) (x := e) le_rfl
    push_cast; linarith
  unfold sigConst
  dsimp only
  split_ifs with hl hu
  · refine concave_ge (by exact_mod_cast hl) h1 h2 ((?_ : _ ≤ _).trans (hlow l))
      ((?_ : _ ≤ _).trans (hlow u))
    · exact_mod_cast min_le_left _ _
    · exact_mod_cast min_le_right _ _
  · have hm : min u 0 = 0 := min_eq_right hu.le
    rw [hm]
    set k := min (tangentAt s (min t 0) l) (tangentAt s (min t 0) 0)
    have hk1 : ((min k (sigLo u - s * u) : ℚ) : ℝ) ≤ k := by exact_mod_cast min_le_left _ _
    rcases le_total z 0 with hz | hz
    · have := tangentAt_le (s := s) (min_le_right t 0) (le_refl (0 : ℚ)) h1 (by simpa using hz)
      linarith
    · have h0 := tangentAt_le (s := s) (min_le_right t 0) (le_refl (0 : ℚ)) (l := l) (z := 0)
        (by exact_mod_cast (not_le.1 hl).le) (by simp)
      refine concave_ge le_rfl hz h2 (by rw [mul_zero] at h0 ⊢; linarith) ?_
      exact (by exact_mod_cast min_le_right _ _ : ((min k (sigLo u - s * u) : ℚ) : ℝ) ≤
        ((sigLo u - s * u : ℚ) : ℝ)).trans (hlow u)
  · have hm : min u 0 = u := min_eq_left (not_lt.1 hu)
    rw [hm]
    have := tangentAt_le (s := s) (min_le_right t 0) (not_lt.1 hu) h1 h2
    linarith

lemma floorL_le (q : ℚ) : floorL q ≤ q := by
  unfold floorL
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

lemma sigBelow_le {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    ((sigBelow l u).1 : ℝ) * z + (sigBelow l u).2 ≤ sigR z := by
  unfold sigBelow
  dsimp only
  have h := sigConst_le (floorL (slopePoint l u).1) (slopePoint l u).2 h1 h2
  have hf : ((floorL (sigConst (floorL (slopePoint l u).1) (slopePoint l u).2 l u) : ℚ) : ℝ) ≤
      sigConst (floorL (slopePoint l u).1) (slopePoint l u).2 l u := by exact_mod_cast floorL_le _
  linarith

/-- The value `y` is between the lines at `z`. -/
def Lines.Holds (r : Lines) (z y : ℝ) : Prop := r.a * z + r.b ≤ y ∧ y ≤ r.c * z + r.d

/-- **The sigmoid lies between its lines** on `[l, u]`. -/
theorem sigLines_mem {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (sigLines l u).Holds z (sigR z) := by
  refine ⟨sigBelow_le h1 h2, ?_⟩
  have h := sigBelow_le (l := -u) (u := -l) (z := -z) (by push_cast; linarith)
    (by push_cast; linarith)
  rw [sigR_neg] at h
  simp only [sigLines]
  push_cast
  linarith

/-- **tanh lies between its lines** on `[l, u]`. -/
theorem tanhLines_mem {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (tanhLines l u).Holds z (Real.tanh z) := by
  obtain ⟨g1, g2⟩ := sigLines_mem (l := 2 * l) (u := 2 * u) (z := 2 * z) (by push_cast; linarith)
    (by push_cast; linarith)
  rw [tanh_eq]
  simp only [tanhLines, Lines.Holds]
  push_cast
  constructor <;> linarith

/-- Lines moved apart by the error of a computed value hold for it. -/
lemma Lines.Holds.widen {r : Lines} {z y y' : ℝ} (h : r.Holds z y) {e : ℚ} (he : |y' - y| ≤ e) :
    (r.widen e).Holds z y' := by
  obtain ⟨h1, h2⟩ := h
  have := abs_le.1 he
  simp only [Lines.widen, Lines.Holds]
  push_cast
  constructor <;> linarith

end SmoothLine

end NeuralNet

end Englib
