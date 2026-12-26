/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph
public import Englib.Core.NeuralNet.SmoothLine.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Lines below and above smooth functions

The sigmoid `σ` is convex on `z ≤ 0` and concave on `z ≥ 0`. On an interval, a line lies below it as
soon as it does at a few points: under a tangent on the convex side, and at the ends on the concave
side. `sigConst` computes, from bounds of `e^x`, a constant for **any** slope, so the choice of the
slope needs no proof. The lines above, and those of tanh, follow by symmetry.

The exponential is convex, and so is `1 / z` above 0: a line is above them when it is above their
ends, and below them when it is below a tangent. The sine and cosine have the lines of
`Englib.Core.NeuralNet.TrigLine`.

## Main statements

* `SmoothLine.sigConst_le`: `s z + sigConst s t l u ≤ σ(z)` on `[l, u]`, whatever `s` and `t`.
* `SmoothLine.sigLines_mem`, `SmoothLine.tanhLines_mem`: **the sigmoid and tanh lie between their
  lines** on `[l, u]`.
* `SmoothLine.expLines_mem`, `SmoothLine.recipLines_mem`, `SmoothLine.sinLines_mem`,
  `SmoothLine.cosLines_mem`: the same for the exponential, the reciprocal, the sine and the cosine.

## Tags

sigmoid, hyperbolic tangent, exponential, reciprocal, sine, cosine, linear relaxation,
neural network

## Summary

- Contents: lines below and above the sigmoid, tanh, the exponential, the reciprocal, the sine and
  the cosine on an interval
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

/-! ### The exponential -/

lemma le_ceilL (q : ℚ) : q ≤ ceilL q := by
  have := floorL_le (-q); unfold ceilL; linarith

/-- **The line of `expAbove` is above the exponential** between two points where `P` and `Q` are. -/
theorem le_expAbove {P Q a b : ℚ} {z : ℝ} (hP : Real.exp a ≤ P) (hQ : Real.exp b ≤ Q)
    (h1 : (a : ℝ) ≤ z) (h2 : z ≤ b) :
    Real.exp z ≤ (expAbove P Q a b).1 * z + (expAbove P Q a b).2 := by
  unfold expAbove
  dsimp only
  generalize (if a < b then floorL ((Q - P) / (b - a)) else 0) = s
  have hc := le_ceilL (max (P - s * a) (Q - s * b))
  have c1 : (P : ℝ) - s * a ≤ ceilL (max (P - s * a) (Q - s * b)) := by
    exact_mod_cast (le_max_left _ _).trans hc
  have c2 : (Q : ℝ) - s * b ≤ ceilL (max (P - s * a) (Q - s * b)) := by
    exact_mod_cast (le_max_right _ _).trans hc
  generalize (ceilL (max (P - s * a) (Q - s * b)) : ℝ) = k at c1 c2 ⊢
  rcases (h1.trans h2).eq_or_lt with hab | hab
  · obtain rfl : z = a := le_antisymm (hab ▸ h2) h1
    linarith
  · have hd : 0 < (b : ℝ) - a := by linarith
    have hx := convexOn_exp.2 (mem_univ (a : ℝ)) (mem_univ (b : ℝ))
      (show (0 : ℝ) ≤ (b - z) / (b - a) from div_nonneg (by linarith) hd.le)
      (show (0 : ℝ) ≤ (z - a) / (b - a) from div_nonneg (by linarith) hd.le)
      (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
    have e : ((b : ℝ) - z) / (b - a) * a + (z - a) / (b - a) * b = z := by field_simp; ring
    simp only [smul_eq_mul] at hx
    rw [e] at hx
    refine hx.trans ?_
    have m1 := mul_le_mul_of_nonneg_left (hP.trans (show (P : ℝ) ≤ s * a + k by linarith))
      (show (0 : ℝ) ≤ (b - z) / (b - a) from div_nonneg (by linarith) hd.le)
    have m2 := mul_le_mul_of_nonneg_left (hQ.trans (show (Q : ℝ) ≤ s * b + k by linarith))
      (show (0 : ℝ) ≤ (z - a) / (b - a) from div_nonneg (by linarith) hd.le)
    refine (add_le_add m1 m2).trans (le_of_eq ?_)
    field_simp; ring

/-- **The line of `expBelow` is below the exponential** on `[a, b]`, for `P ≤ e^t ≤ Q`. -/
theorem expBelow_le {P Q t a b : ℚ} {z : ℝ} (hP : (P : ℝ) ≤ Real.exp t) (hQ : Real.exp t ≤ Q)
    (h1 : (a : ℝ) ≤ z) (h2 : z ≤ b) :
    (expBelow P Q t a b).1 * z + (expBelow P Q t a b).2 ≤ Real.exp z := by
  unfold expBelow
  dsimp only
  generalize floorL P = s
  have hf : ((floorL (min (expTangent P Q t a - s * a) (expTangent P Q t b - s * b)) : ℚ) : ℝ) ≤
      ((min (expTangent P Q t a - s * a) (expTangent P Q t b - s * b) : ℚ) : ℝ) := by
    exact_mod_cast floorL_le _
  have tan : ∀ e : ℚ, (expTangent P Q t e : ℝ) ≤ Real.exp t * (1 + e - t) := fun e => by
    unfold expTangent
    rcases le_total 0 ((1 : ℝ) + e - t) with h | h
    · refine le_trans (b := (P : ℝ) * (1 + e - t)) ?_ (mul_le_mul_of_nonneg_right hP h)
      exact_mod_cast min_le_left _ _
    · refine le_trans (b := (Q : ℝ) * (1 + e - t)) ?_ (mul_le_mul_of_nonpos_right hQ h)
      exact_mod_cast min_le_right _ _
  have c1 : ((min (expTangent P Q t a - s * a) (expTangent P Q t b - s * b) : ℚ) : ℝ) ≤
      expTangent P Q t a - s * a := by exact_mod_cast min_le_left _ _
  have c2 : ((min (expTangent P Q t a - s * a) (expTangent P Q t b - s * b) : ℚ) : ℝ) ≤
      expTangent P Q t b - s * b := by exact_mod_cast min_le_right _ _
  have hl := linear_ge (m := Real.exp t - s) (n := Real.exp t * (1 - t)) h1 h2
    (hf.trans (c1.trans (by linarith [tan a]))) (hf.trans (c2.trans (by linarith [tan b])))
  have h3 : Real.exp t * (1 + z - t) ≤ Real.exp z := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z - t)) (Real.exp_pos t).le
    rw [← Real.exp_add, add_sub_cancel] at this
    linarith
  linarith

/-- **The exponential lies between its lines** on `[l, u]`. -/
theorem expLines_mem {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (expLines l u).Holds z (Real.exp z) :=
  ⟨expBelow_le (expDn_le _) (le_expUp _) h1 h2, le_expAbove (le_expUp _) (le_expUp _) h1 h2⟩

/-! ### The reciprocal -/

/-- The lines of `recipPos` hold above 0. -/
lemma recipPos_mem {l u : ℚ} (h0 : 0 < l) {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (recipPos l u).Holds z (1 / z) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast h0
  have hz : 0 < z := by linarith
  have hu : (0 : ℝ) < u := by linarith
  unfold recipPos
  dsimp only
  constructor
  · dsimp only
    generalize floorL (-1 / ((l + u) / 2 * ((l + u) / 2))) = s
    have ht : (0 : ℝ) < (l + u) / 2 := by linarith
    set t : ℚ := (l + u) / 2 with hte
    have ht' : (0 : ℝ) < t := by rw [hte]; push_cast; exact ht
    generalize hk : floorL (min (2 / t - l / (t * t) - s * l) (2 / t - u / (t * t) - s * u)) = k
    have hf : (k : ℝ) ≤
        ((min (2 / t - l / (t * t) - s * l) (2 / t - u / (t * t) - s * u) : ℚ) : ℝ) := by
      rw [← hk]; exact_mod_cast floorL_le _
    have c1 : ((min (2 / t - l / (t * t) - s * l) (2 / t - u / (t * t) - s * u) : ℚ) : ℝ) ≤
        2 / t - l / (t * t) - s * l := by exact_mod_cast min_le_left _ _
    have c2 : ((min (2 / t - l / (t * t) - s * l) (2 / t - u / (t * t) - s * u) : ℚ) : ℝ) ≤
        2 / t - u / (t * t) - s * u := by exact_mod_cast min_le_right _ _
    have hl' := linear_ge (m := -(1 / ((t : ℝ) * t)) - s) (n := 2 / t) (k := k) h1 h2
      (by rw [show (-(1 / ((t : ℝ) * t)) - s) * l = -(l / (t * t)) - s * l by ring]; linarith)
      (by rw [show (-(1 / ((t : ℝ) * t)) - s) * u = -(u / (t * t)) - s * u by ring]; linarith)
    have h3 : 2 / (t : ℝ) - z / (t * t) ≤ 1 / z := by
      have : 1 / z - (2 / (t : ℝ) - z / (t * t)) = (z - t) ^ 2 / (z * (t * t)) := by
        field_simp; ring
      have h4 : 0 ≤ (z - t) ^ 2 / (z * ((t : ℝ) * t)) := by positivity
      linarith
    rw [show (-(1 / ((t : ℝ) * t)) - s) * z = -(z / (t * t)) - s * z by ring] at hl'
    linarith
  · dsimp only
    generalize floorL (-1 / (l * u)) = s
    have hc := le_ceilL (max (1 / l - s * l) (1 / u - s * u))
    have c1 : (1 : ℝ) / l - s * l ≤ ceilL (max (1 / l - s * l) (1 / u - s * u)) := by
      exact_mod_cast (le_max_left _ _).trans hc
    have c2 : (1 : ℝ) / u - s * u ≤ ceilL (max (1 / l - s * l) (1 / u - s * u)) := by
      exact_mod_cast (le_max_right _ _).trans hc
    generalize (ceilL (max (1 / l - s * l) (1 / u - s * u)) : ℝ) = k at c1 c2 ⊢
    -- below the chord, which is at most the line at the ends
    have h3 : 1 / z ≤ 1 / l + 1 / u - z / (l * u) := by
      have : 1 / (l : ℝ) + 1 / u - z / (l * u) - 1 / z = (z - l) * (u - z) / (z * (l * u)) := by
        field_simp; ring
      have h4 : 0 ≤ (z - l) * (u - z) / (z * ((l : ℝ) * u)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have a1 : 1 / (l : ℝ) = 1 / l + 1 / u - l / (l * u) := by field_simp; ring
    have a2 : 1 / (u : ℝ) = 1 / l + 1 / u - u / (l * u) := by field_simp; ring
    have hl' := linear_ge (m := 1 / ((l : ℝ) * u) + s) (n := k - 1 / l - 1 / u) (k := 0) h1 h2
      (by rw [show (1 / ((l : ℝ) * u) + s) * l = l / (l * u) + s * l by ring]; linarith)
      (by rw [show (1 / ((l : ℝ) * u) + s) * u = u / (l * u) + s * u by ring]; linarith)
    rw [show (1 / ((l : ℝ) * u) + s) * z = z / (l * u) + s * z by ring] at hl'
    linarith

/-- **The reciprocal lies between its lines** on an interval that leaves out 0. -/
theorem recipLines_mem {l u : ℚ} {r : Lines} (hr : recipLines l u = some r) {z : ℝ}
    (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) : r.Holds z (1 / z) := by
  unfold recipLines at hr
  split_ifs at hr with h h'
  · obtain rfl := Option.some.inj hr
    exact recipPos_mem h h1 h2
  · obtain rfl := (Option.some.inj hr).symm
    obtain ⟨g1, g2⟩ := recipPos_mem (l := -u) (u := -l) (z := -z) (by linarith)
      (by push_cast; linarith) (by push_cast; linarith)
    have e : 1 / -z = -(1 / z) := by rw [div_neg]
    rw [e] at g1 g2
    simp only [Lines.Holds]
    push_cast
    constructor <;> linarith

/-! ### The sine and cosine -/

/-- Every line that `trigBelow` may choose is below the function. -/
lemma trigBelow_le {ps : List TrigLine.Sample} {h m : ℚ} {z y : ℝ}
    (hs : ∀ s : ℚ, s * z + TrigLine.lowConst s h ps ≤ y) :
    (trigBelow h m ps).1 * z + (trigBelow h m ps).2 ≤ y := by
  have line : ∀ s : ℚ, ((floorL s : ℚ) : ℝ) * z +
      (floorL (TrigLine.lowConst (floorL s) h ps) : ℚ) ≤ y := fun s => by
    have : ((floorL (TrigLine.lowConst (floorL s) h ps) : ℚ) : ℝ) ≤
        TrigLine.lowConst (floorL s) h ps := by exact_mod_cast floorL_le _
    linarith [hs (floorL s)]
  unfold trigBelow
  dsimp only
  have key : ∀ (qs : List TrigLine.Sample) (r : ℚ × ℚ), (r.1 : ℝ) * z + r.2 ≤ y →
      ((qs.foldl (fun r p =>
        if r.1 * m + r.2 + h * h / 2 <
            floorL p.a * m + floorL (TrigLine.lowConst (floorL p.a) h ps) then
          (floorL p.a, floorL (TrigLine.lowConst (floorL p.a) h ps)) else r) r).1 : ℝ) * z +
      (qs.foldl (fun r p =>
        if r.1 * m + r.2 + h * h / 2 <
            floorL p.a * m + floorL (TrigLine.lowConst (floorL p.a) h ps) then
          (floorL p.a, floorL (TrigLine.lowConst (floorL p.a) h ps)) else r) r).2 ≤ y := by
    intro qs
    induction qs with
    | nil => intro r hr; exact hr
    | cons q qs ih =>
      intro r hr
      rw [List.foldl_cons]
      refine ih _ ?_
      split_ifs
      · exact line q.a
      · exact hr
  exact key ps _ (line _)

/-- **The sine lies between its lines** on `[l, u]`. -/
theorem sinLines_mem {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (sinLines l u).Holds z (Real.sin z) := by
  have a := trigBelow_le (m := (l + u) / 2)
    (TrigLine.samples_le TrigLine.sin_taylor TrigLine.sinS_holds h1 h2)
  have b := trigBelow_le (m := (l + u) / 2) (TrigLine.samples_le (f := fun x => -Real.sin x)
    TrigLine.negSin_taylor TrigLine.negSinS_holds h1 h2)
  refine ⟨a, ?_⟩
  simp only [sinLines, trigLines]
  push_cast
  linarith

/-- **The cosine lies between its lines** on `[l, u]`. -/
theorem cosLines_mem {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (cosLines l u).Holds z (Real.cos z) := by
  have a := trigBelow_le (m := (l + u) / 2)
    (TrigLine.samples_le TrigLine.cos_taylor TrigLine.cosS_holds h1 h2)
  have b := trigBelow_le (m := (l + u) / 2) (TrigLine.samples_le (f := fun x => -Real.cos x)
    TrigLine.negCos_taylor TrigLine.negCosS_holds h1 h2)
  refine ⟨a, ?_⟩
  simp only [cosLines, trigLines]
  push_cast
  linarith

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
