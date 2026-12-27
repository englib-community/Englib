/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# One solution in a tube around an approximate one

`n` equations `F(x) = 0` in `n` unknowns, an approximate solution `c`, and an approximate inverse
`Y` of the slopes of `F`. The errors of the unknowns are measured in given sizes `w > 0`: the point
`x` lies in the tube of size `R` when `|xᵢ − cᵢ| ≤ R wᵢ` for every `i`.

If one correction `x ↦ x − Y F(x)` shrinks the distance of any two points of the tube by a factor
`q < 1`, and the correction at `c` is at most `ρ w` with `ρ ≤ (1 − q) R`, then the tube holds
exactly one solution, and it is within `ρ w / (1 − q)` of `c`. This is the Krawczyk test
(`Core.Equations.Krawczyk`) for equations given as functions, with the box centred at `c`; it is
used for solutions that move with a parameter, followed by a polynomial.

## Main definitions

* `Tube.Near`: a point of the tube.
* `Tube.Facts`: what the test needs.

## Main statements

* `Tube.Facts.exists_unique`: **exactly one solution in the tube**, and its distance from `c`.
* `Tube.Facts.near_of_small`: a point of the tube that almost solves the equations is near the
  solution. This gives the continuity of a solution that moves.
* `Tube.Facts.regular`: the slopes have an inverse everywhere in the tube.

## Tags

nonlinear equations, Krawczyk, contraction, continuation, parameter

## Summary

- Listed as: `Core.Equations.Tube`
- Contents: a system of equations near an approximate solution
- Results: **exactly one solution in a tube**, its distance from the approximate one, and no
  singular point in the tube
-/

@[expose] public section

open Matrix

namespace Englib

namespace Tube

variable {n : ℕ}

/-- `x` is within `R w` of `c`. -/
def Near (w c : Fin n → ℝ) (R : ℝ) (x : Fin n → ℝ) : Prop := ∀ i, |x i - c i| ≤ R * w i

/-- What the test needs: sizes `w > 0`, a factor `q < 1`, slopes `S` between any two points of the
tube with `|I − Y S| w ≤ q w`, and a small correction at `c`. -/
structure Facts (F : (Fin n → ℝ) → Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) (w c : Fin n → ℝ)
    (R q ρ : ℝ) : Prop where
  /-- The sizes are positive. -/
  w_pos : ∀ i, 0 < w i
  /-- The factor is below 1. -/
  q_lt : q < 1
  /-- The factor is not negative. -/
  q_nonneg : 0 ≤ q
  /-- Slopes between two points of the tube. -/
  slope : ∀ x y, Near w c R x → Near w c R y → ∃ S : Matrix (Fin n) (Fin n) ℝ,
    F x - F y = S *ᵥ (x - y) ∧ ∀ i, ∑ j, |(1 - Y * S) i j| * w j ≤ q * w i
  /-- The correction at `c`. -/
  start : ∀ i, |(Y *ᵥ F c) i| ≤ ρ * w i
  /-- The correction is small. -/
  small : ρ ≤ (1 - q) * R

/-- A matrix `S` with `|I − Y S| w ≤ q w`: the size of `e` from the size of `Y S e`. -/
lemma size_le {Y S : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q : ℝ} (hw : ∀ i, 0 < w i)
    (hq : q < 1) (h : ∀ i, ∑ j, |(1 - Y * S) i j| * w j ≤ q * w i) {e : Fin n → ℝ} {σ : ℝ}
    (he : ∀ i, |(Y *ᵥ (S *ᵥ e)) i| ≤ σ * w i) (i : Fin n) : |e i| ≤ σ / (1 - q) * w i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => |e j| / w j) hne
  set T := |e m| / w m with hT
  have hle : ∀ j, |e j| ≤ T * w j := fun j => by
    have := hm j (Finset.mem_univ j)
    rwa [div_le_iff₀ (hw j)] at this
  have hsplit : e m = ((1 - Y * S) *ᵥ e) m + (Y *ᵥ (S *ᵥ e)) m := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    simp
  have hT0 : 0 ≤ T := div_nonneg (abs_nonneg _) (hw m).le
  have h1 : |((1 - Y * S) *ᵥ e) m| ≤ T * (q * w m) := by
    calc |((1 - Y * S) *ᵥ e) m| ≤ ∑ j, |(1 - Y * S) m j * e j| := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, T * (|(1 - Y * S) m j| * w j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (hle j) (abs_nonneg ((1 - Y * S) m j))
        linarith
      _ = T * ∑ j, |(1 - Y * S) m j| * w j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h m) hT0
  have h2 : |e m| ≤ T * (q * w m) + σ * w m := by
    calc |e m| = |((1 - Y * S) *ᵥ e) m + (Y *ᵥ (S *ᵥ e)) m| := by rw [← hsplit]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 (he m))
  have h3 : T * w m = |e m| := div_mul_cancel₀ _ (hw m).ne'
  have h4 : T ≤ σ / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    have : T * (1 - q) * w m ≤ σ * w m := by nlinarith
    exact le_of_mul_le_mul_right this (hw m)
  exact (hle i).trans (mul_le_mul_of_nonneg_right h4 (hw i).le)

/-- A matrix `S` with `|I − Y S| w ≤ q w`, `q < 1`: both `S` and `Y` have an inverse. -/
lemma isUnit_of_size {Y S : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q : ℝ}
    (hw : ∀ i, 0 < w i) (hq : q < 1) (h : ∀ i, ∑ j, |(1 - Y * S) i j| * w j ≤ q * w i) :
    IsUnit S.det ∧ IsUnit Y.det := by
  have inj : Function.Injective (Y * S).mulVec := by
    intro x y hxy
    have h0 : (Y * S) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy
    refine sub_eq_zero.1 (funext fun i => ?_)
    have := size_le hw hq h (e := x - y) (σ := 0)
      (fun i => by rw [Matrix.mulVec_mulVec, h0]; simp) i
    simpa using this
  have hu : IsUnit (Y * S).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 inj)
  rw [Matrix.det_mul] at hu
  exact ⟨isUnit_of_mul_isUnit_right hu, isUnit_of_mul_isUnit_left hu⟩

namespace Facts

variable {F : (Fin n → ℝ) → Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ} {w c : Fin n → ℝ}
  {R q ρ : ℝ}

/-- The middle is in the tube when the tube is not empty. -/
lemma near_c (hR : 0 ≤ R) (hw : ∀ i, 0 < w i) : Near w c R c := fun i => by
  simpa using mul_nonneg hR (hw i).le

/-- **A point that almost solves the equations is near the solution**: for two points of the tube,
`|Y (F(x) − F(y))| ≤ σ w` gives `|x − y| ≤ σ w / (1 − q)`. -/
theorem near_of_small (h : Facts F Y w c R q ρ) {x y : Fin n → ℝ} (hx : Near w c R x)
    (hy : Near w c R y) {σ : ℝ} (hs : ∀ i, |(Y *ᵥ (F x - F y)) i| ≤ σ * w i) (i : Fin n) :
    |x i - y i| ≤ σ / (1 - q) * w i := by
  obtain ⟨S, hS, hc⟩ := h.slope x y hx hy
  rw [hS] at hs
  exact size_le h.w_pos h.q_lt hc hs i

/-- **Exactly one solution in the tube**, within `ρ w / (1 − q)` of its middle. -/
theorem exists_unique (h : Facts F Y w c R q ρ) (hR : 0 ≤ R) :
    ∃ x, Near w c R x ∧ F x = 0 ∧ (∀ y, Near w c R y → F y = 0 → y = x) ∧
      Near w c (ρ / (1 - q)) x := by
  have hcc : Near w c R c := near_c hR h.w_pos
  have hq1 : 0 < 1 - q := by linarith [h.q_lt]
  -- One correction, with the errors in units of `w`.
  let g : (Fin n → ℝ) → Fin n → ℝ := fun x => x - Y *ᵥ F x
  have step : ∀ x y, Near w c R x → Near w c R y → ∀ T, 0 ≤ T → (∀ j, |x j - y j| ≤ T * w j) →
      ∀ i, |g x i - g y i| ≤ q * T * w i := by
    intro x y hx hy T hT hxy i
    obtain ⟨S, hS, hc⟩ := h.slope x y hx hy
    have e : g x - g y = (1 - Y * S) *ᵥ (x - y) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hS, Matrix.mulVec_sub]
      simp only [g]
      abel
    have e' := congrFun e i
    simp only [Pi.sub_apply] at e'
    rw [e']
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j, (1 - Y * S) i j * (x - y) j| ≤ ∑ j, |(1 - Y * S) i j * (x - y) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, T * (|(1 - Y * S) i j| * w j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (hxy j) (abs_nonneg ((1 - Y * S) i j))
        simp only [Pi.sub_apply]
        linarith
      _ = T * ∑ j, |(1 - Y * S) i j| * w j := by rw [Finset.mul_sum]
      _ ≤ T * (q * w i) := mul_le_mul_of_nonneg_left (hc i) hT
      _ = q * T * w i := by ring
  have stay : ∀ x, Near w c R x → Near w c R (g x) := by
    intro x hx i
    have h1 := step x c hx hcc R hR hx i
    have h2 : |g c i - c i| ≤ ρ * w i := by
      have : g c i - c i = -(Y *ᵥ F c) i := by simp [g]
      rw [this, abs_neg]
      exact h.start i
    calc |g x i - c i| = |(g x i - g c i) + (g c i - c i)| := by ring_nf
      _ ≤ q * R * w i + ρ * w i := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ R * w i := by nlinarith [h.small, h.w_pos i]
  let up : (Fin n → ℝ) → Fin n → ℝ := fun u i => c i + w i * u i
  let down : (Fin n → ℝ) → Fin n → ℝ := fun x i => (x i - c i) / w i
  have ud : ∀ x, up (down x) = x := fun x => funext fun i => by
    simp only [up, down]
    field_simp [(h.w_pos i).ne']
    ring
  have du : ∀ u, down (up u) = u := fun u => funext fun i => by
    simp only [up, down]
    field_simp [(h.w_pos i).ne']
    ring
  let H : (Fin n → ℝ) → Fin n → ℝ := fun u => down (g (up u))
  let s : Set (Fin n → ℝ) := Metric.closedBall 0 R
  have mem : ∀ u, u ∈ s ↔ Near w c R (up u) := by
    intro u
    rw [Metric.mem_closedBall, dist_pi_le_iff hR]
    refine forall_congr' fun i => ?_
    have hw := h.w_pos i
    simp only [up, Pi.zero_apply, Real.dist_eq, sub_zero, add_sub_cancel_left, abs_mul,
      abs_of_pos hw]
    rw [mul_comm R]
    exact (mul_le_mul_iff_of_pos_left hw).symm
  have maps : Set.MapsTo H s s := fun u hu => by
    rw [mem]
    change Near w c R (up (down _))
    rw [ud]
    exact stay _ ((mem u).1 hu)
  have hdist : ∀ u ∈ s, ∀ v ∈ s, dist (H u) (H v) ≤ q * dist u v := by
    intro u hu v hv
    refine (dist_pi_le_iff (mul_nonneg h.q_nonneg dist_nonneg)).2 fun i => ?_
    have hw := h.w_pos i
    have := step _ _ ((mem u).1 hu) ((mem v).1 hv) (dist u v) dist_nonneg (fun j => by
      have hj := h.w_pos j
      simp only [up, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hj]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by rw [← Real.dist_eq]; exact dist_le_pi_dist u v j)
        hj.le) i
    rw [Real.dist_eq]
    simp only [H, down]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact this
  let K : NNReal := ⟨q, h.q_nonneg⟩
  have hK : ContractingWith K (maps.restrict H s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact h.q_lt, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact hdist a a.property b b.property
  have h0 : (0 : Fin n → ℝ) ∈ s := by simpa [s] using hR
  obtain ⟨u, hu, hfix, -⟩ := hK.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps h0
    (edist_ne_top _ _)
  have hnear := (mem u).1 hu
  have hg : g (up u) = up u := by
    have := congrArg up (show H u = u from hfix)
    simpa only [H, ud] using this
  -- `Y F = 0` gives `F = 0`, because `Y` has an inverse.
  obtain ⟨S, -, hS⟩ := h.slope c c hcc hcc
  have hY := (isUnit_of_size h.w_pos h.q_lt hS).2
  have hF : F (up u) = 0 := by
    have : Y *ᵥ F (up u) = 0 := by simpa [g] using hg
    exact Matrix.eq_zero_of_mulVec_eq_zero hY.ne_zero this
  refine ⟨up u, hnear, hF, fun y hy hy0 => ?_, fun i => ?_⟩
  · funext i
    have := h.near_of_small hy hnear (σ := 0) (fun i => by rw [hy0, hF]; simp) i
    simpa [sub_eq_zero] using this
  · refine h.near_of_small hnear hcc (fun i => ?_) i
    rw [hF, zero_sub, Matrix.mulVec_neg, Pi.neg_apply, abs_neg]
    exact h.start i

/-- **No singular point**: slopes that belong to a point of the tube have an inverse. -/
theorem regular (h : Facts F Y w c R q ρ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i, ∑ j, |(1 - Y * S) i j| * w j ≤ q * w i) : S.det ≠ 0 :=
  (isUnit_of_size h.w_pos h.q_lt hS).1.ne_zero

end Facts

end Tube

end Englib
