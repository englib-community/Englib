/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig
public import Englib.Core.NeuralNet.TrigLine.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lines below and above the sine and cosine

The sine and cosine bend both ways, but their derivatives change at most as fast as the angle: at a
distance `h` of a point, they are within `h² / 2` of their tangent there. An interval is cut into
equal cells (`cells`), with a point in the middle of each. For **any** slope, `lowConst` computes
from these points a constant that puts the line below the function on the whole interval. A slope 0
gives the range. The angle is in radians, and the interval may be of any length, but the bounds are
of use for a few radians at most.

## Main statements

* `TrigLine.taylor_ge`: a function is above its tangent less `(z − t)² / 2`, if its derivative
  changes at most as fast as its argument.
* `TrigLine.lowConst_le`: `s z + lowConst s h ps ≤ f(z)` within `h` of a sample, whatever `s`.
* `TrigLine.sin_mem`, `TrigLine.cos_mem`: **the sine and cosine lie in the computed ranges**.

## Tags

sine, cosine, linear relaxation, range

## Summary

- Contents: lines below and above the sine and cosine on an interval, and their ranges there
- Results: **the functions lie in the computed ranges, at every real point of the interval**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace TrigLine

open TrigBounds

/-- **A function above its tangent, less half the square of the distance**, if its derivative
changes at most as fast as its argument. -/
theorem taylor_ge {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hl : ∀ x y, |f' x - f' y| ≤ |x - y|) (t z : ℝ) :
    f t + f' t * (z - t) - (z - t) ^ 2 / 2 ≤ f z := by
  have hd' : ∀ x, HasDerivAt (fun y => f y + y ^ 2 / 2) (f' x + x) x := fun x => by
    have := (hd x).add ((hasDerivAt_pow 2 x).div_const 2)
    convert this using 1
    simp
  have hc : ConvexOn ℝ Set.univ (fun y => f y + y ^ 2 / 2) := by
    refine Monotone.convexOn_univ_of_deriv (fun x => (hd' x).differentiableAt) ?_
    have : deriv (fun y => f y + y ^ 2 / 2) = fun x => f' x + x := funext fun x => (hd' x).deriv
    rw [this]
    intro x y hxy
    have h := hl x y
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)] at h
    have := (abs_le.1 h).2
    change f' x + x ≤ f' y + y
    linarith
  rcases lt_trichotomy t z with h | rfl | h
  · have := hc.le_slope_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ z) h (hd' t)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    nlinarith
  · simp
  · have := hc.slope_le_of_hasDerivAt (Set.mem_univ z) (Set.mem_univ t) h (hd' t)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith

/-- What a sample says of a function `f` of derivative `f'`. -/
def Sample.Holds (p : Sample) (f f' : ℝ → ℝ) : Prop :=
  (p.v : ℝ) ≤ f p.t ∧ (p.a : ℝ) ≤ f' p.t ∧ f' p.t ≤ p.b

/-- **Around one sample, any slope.** -/
theorem sampleConst_le {f f' : ℝ → ℝ} (hT : ∀ t z, f t + f' t * (z - t) - (z - t) ^ 2 / 2 ≤ f z)
    {p : Sample} (hp : p.Holds f f') {s h : ℚ} {z : ℝ} (hz : |z - p.t| ≤ h) :
    s * z + sampleConst s h p ≤ f z := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hT := hT p.t z
  have hM : |f' p.t - s| ≤ ((max (s - p.a) (p.b - s) : ℚ) : ℝ) := by
    push_cast
    exact abs_le.2 ⟨by linarith [le_max_left ((s : ℝ) - p.a) (p.b - s)],
      by linarith [le_max_right ((s : ℝ) - p.a) (p.b - s)]⟩
  have hm := mul_le_mul hM hz (abs_nonneg _) ((abs_nonneg _).trans hM)
  rw [← abs_mul] at hm
  have h4 := neg_abs_le ((f' p.t - s) * (z - p.t))
  have h5 : (z - p.t) ^ 2 ≤ (h : ℝ) * h := by
    rw [← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) hz
  unfold sampleConst
  push_cast at hm ⊢
  linarith

/-- **Around any of the samples, any slope.** -/
theorem lowConst_le {f f' : ℝ → ℝ} (hT : ∀ t z, f t + f' t * (z - t) - (z - t) ^ 2 / 2 ≤ f z)
    {ps : List Sample} {p : Sample} (hm : p ∈ ps) (hp : p.Holds f f') (s : ℚ) {h : ℚ} {z : ℝ}
    (hz : |z - p.t| ≤ h) : s * z + lowConst s h ps ≤ f z := by
  refine le_trans ?_ (sampleConst_le hT hp (s := s) hz)
  have key : ∀ (qs : List Sample) (m : ℚ),
      qs.foldl (fun m q => min m (sampleConst s h q)) m ≤ m ∧
        ∀ q ∈ qs, qs.foldl (fun m q => min m (sampleConst s h q)) m ≤ sampleConst s h q := by
    intro qs
    induction qs with
    | nil => intro m; simp
    | cons a qs ih =>
      intro m
      obtain ⟨g1, g2⟩ := ih (min m (sampleConst s h a))
      refine ⟨g1.trans (min_le_left _ _), fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact g1.trans (min_le_right _ _)
      · exact g2 q hq
  have : lowConst s h ps ≤ sampleConst s h p := by
    rcases ps with _ | ⟨a, ps⟩
    · simp at hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact (key _ _).1
      · exact (key _ _).2 p hm
  have : ((lowConst s h ps : ℚ) : ℝ) ≤ sampleConst s h p := by exact_mod_cast this
  linarith

/-- Every point of an interval is in one of its cells. -/
lemma exists_mid {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    ∃ t ∈ mids l u, |z - t| ≤ (half l u : ℚ) := by
  have key : ∀ n : ℕ, 0 < n → z ≤ l + 2 * n * (half l u : ℚ) →
      ∃ k < n, |z - ((l + (2 * k + 1 : ℕ) * half l u : ℚ) : ℝ)| ≤ (half l u : ℚ) := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (lt_irrefl 0)
    | succ n ih =>
      intro _ h
      by_cases hz : (l : ℝ) + 2 * n * (half l u : ℚ) ≤ z
      · refine ⟨n, Nat.lt_succ_self n, abs_le.2 ⟨?_, ?_⟩⟩ <;> push_cast at h ⊢ <;> linarith
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hz; linarith
        · obtain ⟨k, hk, h3⟩ := ih hn (not_le.1 hz).le
          exact ⟨k, hk.trans (Nat.lt_succ_self n), h3⟩
  obtain ⟨k, hk, h⟩ := key cells (by decide) (by
    refine h2.trans (le_of_eq ?_)
    have : (cells : ℝ) ≠ 0 := by simp [cells]
    unfold half; push_cast; field_simp; ring)
  exact ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, h⟩

/-- **The samples of an interval**: any slope gives a line below the function on it. -/
theorem samples_le {f f' : ℝ → ℝ} (hT : ∀ t z, f t + f' t * (z - t) - (z - t) ^ 2 / 2 ≤ f z)
    {g : Angle → Sample} (hg : ∀ t, (g (t, sinCosQ t)).t = t ∧ (g (t, sinCosQ t)).Holds f f')
    {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) (s : ℚ) :
    s * z + lowConst s (half l u) ((angles l u).map g) ≤ f z := by
  obtain ⟨t, ht, h⟩ := exists_mid h1 h2
  refine lowConst_le hT (List.mem_map_of_mem (List.mem_map_of_mem ht)) (hg t).2 s ?_
  rw [(hg t).1]; exact h

lemma sin_taylor (t z : ℝ) :
    Real.sin t + Real.cos t * (z - t) - (z - t) ^ 2 / 2 ≤ Real.sin z :=
  taylor_ge Real.hasDerivAt_sin Real.abs_cos_sub_cos_le t z

lemma negSin_taylor (t z : ℝ) :
    -Real.sin t + -Real.cos t * (z - t) - (z - t) ^ 2 / 2 ≤ -Real.sin z :=
  taylor_ge (f := fun x => -Real.sin x) (f' := fun x => -Real.cos x)
    (fun x => (Real.hasDerivAt_sin x).neg) (fun x y => by
      rw [neg_sub_neg, abs_sub_comm x y]; exact Real.abs_cos_sub_cos_le y x) t z

lemma cos_taylor (t z : ℝ) :
    Real.cos t + -Real.sin t * (z - t) - (z - t) ^ 2 / 2 ≤ Real.cos z :=
  taylor_ge (f' := fun x => -Real.sin x) Real.hasDerivAt_cos (fun x y => by
    rw [neg_sub_neg, abs_sub_comm x y]; exact Real.abs_sin_sub_sin_le y x) t z

lemma negCos_taylor (t z : ℝ) :
    -Real.cos t + Real.sin t * (z - t) - (z - t) ^ 2 / 2 ≤ -Real.cos z :=
  taylor_ge (f := fun x => -Real.cos x) (fun x => by
    have := (Real.hasDerivAt_cos x).neg
    rw [neg_neg] at this
    exact this) Real.abs_sin_sub_sin_le t z

/-- The bounds of the sine and cosine at a point. -/
lemma sinCosQ_mem (t : ℚ) :
    ((((sinCosQ t).1.1 - (sinCosQ t).1.2 : ℚ) : ℝ) ≤ Real.sin t ∧
      Real.sin t ≤ (((sinCosQ t).1.1 + (sinCosQ t).1.2 : ℚ) : ℝ)) ∧
    ((((sinCosQ t).2.1 - (sinCosQ t).2.2 : ℚ) : ℝ) ≤ Real.cos t ∧
      Real.cos t ≤ (((sinCosQ t).2.1 + (sinCosQ t).2.2 : ℚ) : ℝ)) := by
  rw [sinCosQ_eq]
  exact ⟨⟨sinLo_le t, le_sinHi t⟩, ⟨cosLo_le t, le_cosHi t⟩⟩

lemma sinS_holds (t : ℚ) : (sinS (t, sinCosQ t)).t = t ∧
    (sinS (t, sinCosQ t)).Holds Real.sin Real.cos := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := sinCosQ_mem t
  exact ⟨rfl, h1, h3, h4⟩

lemma negSinS_holds (t : ℚ) : (negSinS (t, sinCosQ t)).t = t ∧
    (negSinS (t, sinCosQ t)).Holds (fun x => -Real.sin x) (fun x => -Real.cos x) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := sinCosQ_mem t
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [negSinS] <;> push_cast at * <;> linarith

lemma cosS_holds (t : ℚ) : (cosS (t, sinCosQ t)).t = t ∧
    (cosS (t, sinCosQ t)).Holds Real.cos (fun x => -Real.sin x) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := sinCosQ_mem t
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [cosS] <;> push_cast at * <;> linarith

lemma negCosS_holds (t : ℚ) : (negCosS (t, sinCosQ t)).t = t ∧
    (negCosS (t, sinCosQ t)).Holds (fun x => -Real.cos x) Real.sin := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := sinCosQ_mem t
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [negCosS] <;> push_cast at * <;> linarith

lemma low_le {f f' : ℝ → ℝ} (hT : ∀ t z, f t + f' t * (z - t) - (z - t) ^ 2 / 2 ≤ f z)
    {g : Angle → Sample} (hg : ∀ t, (g (t, sinCosQ t)).t = t ∧ (g (t, sinCosQ t)).Holds f f')
    (h0 : ∀ z, -1 ≤ f z) {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (low g l u : ℝ) ≤ f z := by
  have := samples_le hT hg h1 h2 0
  unfold low
  push_cast at this ⊢
  exact max_le (h0 z) (by linarith)

/-- **The range of the sine** over `[l, u]`. -/
theorem sin_mem {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (sinLow l u : ℝ) ≤ Real.sin z ∧ Real.sin z ≤ (sinHigh l u : ℝ) := by
  have a := low_le sin_taylor sinS_holds Real.neg_one_le_sin h1 h2
  have b := low_le (f := fun x => -Real.sin x) negSin_taylor negSinS_holds
    (fun z => neg_le_neg (Real.sin_le_one z)) h1 h2
  refine ⟨a, ?_⟩
  unfold sinHigh
  push_cast; linarith

/-- **The range of the cosine** over `[l, u]`. -/
theorem cos_mem {l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    (cosLow l u : ℝ) ≤ Real.cos z ∧ Real.cos z ≤ (cosHigh l u : ℝ) := by
  have a := low_le cos_taylor cosS_holds Real.neg_one_le_cos h1 h2
  have b := low_le (f := fun x => -Real.cos x) negCos_taylor negCosS_holds
    (fun z => neg_le_neg (Real.cos_le_one z)) h1 h2
  refine ⟨a, ?_⟩
  unfold cosHigh
  push_cast; linarith

end TrigLine

end NeuralNet

end Englib
