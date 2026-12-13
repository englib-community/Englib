/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sliding-mode control: robust tracking despite a bounded model error

Sliding-mode control (Slotine and Li, chapter 7) tracks a reference with a model that is only
known up to a bound. For a second-order plant `ẍ = f(x, ẋ) + u` with the tracking error `e`,
the *sliding variable* is `s = ė + λ e` (`λ > 0`). The command cancels the model's estimate of
`f` and adds a switching term `c` that pushes `s` towards `0`:

`ṡ = d(t) − c(t)`, where `|d(t)| ≤ F` is the model error.

If `s · c ≥ k |s|` with `k ≥ F + η` whenever `|s| ≥ φ` (a discontinuous switch `k sign(s)`
with `φ = 0`, or a saturation `k sat(s/φ)` with a boundary layer `φ > 0` that avoids
chattering), then the **sliding condition** `s ṡ ≤ −η |s|` holds outside the layer, and:

* `|s(t)| ≤ max(|s(a)| − η (t − a), φ)`: the layer is reached within `(|s(a)| − φ)/η` and never
  left (`abs_le_max`);
* while `|s| ≤ S`, `|e(t)| ≤ |e(a)| e^{−λ(t−a)} + (S/λ)(1 − e^{−λ(t−a)})`: once in the layer,
  the error tends to within `φ/λ` (`abs_error_le`), and it never exceeds
  `max(|e(a)|, S/λ)` (`abs_error_le_max`).

These hold for every disturbance within the bound: the robustness is in the hypotheses, not
in a model of `d`.

## Main statements

* `SlidingMode.le_of_fence`: the comparison principle used throughout (a non-strict form of
  Mathlib's fencing theorem).
* `SlidingMode.sliding_condition`: a switching term with `k ≥ F + η` gives `s ṡ ≤ −η |s|`.
* `SlidingMode.abs_le_of_layer`: the boundary layer `|s| ≤ φ` is never left.
* `SlidingMode.abs_le_reach`: outside the layer, `|s|` falls at least at rate `η`.
* `SlidingMode.abs_le_max`: both together.
* `SlidingMode.abs_error_le`, `SlidingMode.abs_error_le_max`: the tracking error.

## Implementation notes

`s` is assumed differentiable at every time. This covers a boundary layer with a continuous
saturation (`φ > 0`); an ideal switch (`φ = 0`) has solutions in Filippov's sense, which these
theorems do not model. The command's own limits, the sampling of a digital controller and the
measurement noise are not modelled.

## References

* J.-J. E. Slotine and W. Li, *Applied nonlinear control*, Prentice Hall, 1991, chapter 7.

## Tags

sliding mode, robust control, variable structure, boundary layer, chattering, reaching time

## Summary

- Contents: sliding-mode control of a second-order plant with a bounded model error, with a boundary
  layer (Slotine and Li)
- Results: **the layer is reached by `(s0 − φ)/η` and never left**; **the tracking error stays
  within `max(e0, max(s0, φ)/λ)`** and tends to within `φ/λ`, for every model error within the bound

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Set Real

namespace Englib

namespace SlidingMode

/-- **Comparison principle**: if `f(a) ≤ B(a)` and `f' ≤ B'` wherever `B ≤ f` on `[a, b)`, then
`f ≤ B` on `[a, b]`. -/
theorem le_of_fence {f f' B B' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hB : ∀ x, HasDerivAt B (B' x) x) (ha : f a ≤ B a)
    (bound : ∀ x ∈ Ico a b, B x ≤ f x → f' x ≤ B' x) : ∀ x ∈ Icc a b, f x ≤ B x := by
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < 1 + (x - a) := by linarith [hx.1]
  set δ := ε / (1 + (x - a))
  have hδ : 0 < δ := div_pos hε hpos
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := a) (b := b) (f := f)
    (f' := f') (B := fun y => B y + δ * (1 + (y - a))) (B' := fun y => B' y + δ)
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => (hf y).hasDerivWithinAt)
    (by simp only [sub_self, add_zero, mul_one]; linarith)
    (fun y => by
      have h2 : HasDerivAt (fun y => δ * (1 + (y - a))) δ y := by
        simpa using (((hasDerivAt_id y).sub_const a).const_add 1).const_mul δ
      exact (hB y).add h2)
    (fun y hy hfy => by
      have h1 : B y ≤ f y := by
        rw [hfy]; nlinarith [hy.1]
      linarith [bound y hy h1])
    hx
  have : δ * (1 + (x - a)) = ε := div_mul_cancel₀ ε hpos.ne'
  linarith

/-- **The sliding condition**: if `ṡ = d − c` with `|d| ≤ F`, and the switching term satisfies
`s c ≥ k |s|` with `k ≥ F + η`, then `s ṡ ≤ −η |s|`. -/
theorem sliding_condition {s d c F k η : ℝ} (hd : |d| ≤ F) (hc : k * |s| ≤ s * c)
    (hk : F + η ≤ k) : s * (d - c) ≤ -η * |s| := by
  have h1 : s * d ≤ |s| * F := by
    calc s * d ≤ |s * d| := le_abs_self _
      _ = |s| * |d| := abs_mul s d
      _ ≤ |s| * F := mul_le_mul_of_nonneg_left hd (abs_nonneg s)
  nlinarith [abs_nonneg s]

variable {s s' : ℝ → ℝ} {η φ : ℝ}

/-- **The boundary layer is never left**: if `s ṡ ≤ −η |s|` whenever `|s| ≥ φ` (`η ≥ 0`), and
`|s(a)| ≤ φ`, then `|s(t)| ≤ φ` for every `t ≥ a`. -/
theorem abs_le_of_layer (hs : ∀ τ, HasDerivAt s (s' τ) τ)
    (hr : ∀ τ, φ ≤ |s τ| → s τ * s' τ ≤ -η * |s τ|) (hη : 0 ≤ η) (hφ : 0 ≤ φ) {a t : ℝ}
    (hat : a ≤ t) (ha : |s a| ≤ φ) : |s t| ≤ φ := by
  have key := le_of_fence (f := fun τ => s τ ^ 2) (f' := fun τ => 2 * s τ * s' τ)
    (B := fun _ => φ ^ 2) (B' := fun _ => 0) (a := a) (b := t)
    (fun τ => by simpa using (hs τ).fun_pow 2) (fun _ => hasDerivAt_const _ _)
    (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2)
    (fun τ _ h => by
      have : φ ≤ |s τ| := by
        rw [← abs_of_nonneg hφ]; exact sq_le_sq.1 h
      nlinarith [hr τ this, abs_nonneg (s τ)])
    t ⟨hat, le_rfl⟩
  simpa [abs_of_nonneg hφ] using sq_le_sq.1 key

/-- **Reaching**: outside the layer, `|s|` falls at least at rate `η > 0`: for
`a ≤ t ≤ a + (|s(a)| − φ)/η`, `|s(t)| ≤ |s(a)| − η (t − a)`. -/
theorem abs_le_reach (hs : ∀ τ, HasDerivAt s (s' τ) τ)
    (hr : ∀ τ, φ ≤ |s τ| → s τ * s' τ ≤ -η * |s τ|) (hη : 0 < η) (hφ : 0 ≤ φ) {a t : ℝ}
    (hat : a ≤ t) (ht : t ≤ a + (|s a| - φ) / η) : |s t| ≤ |s a| - η * (t - a) := by
  set c := |s a|
  have hm : ∀ τ ≤ a + (c - φ) / η, φ ≤ c - η * (τ - a) := fun τ hτ => by
    have : η * (τ - a) ≤ c - φ := by
      have := mul_le_mul_of_nonneg_left (show τ - a ≤ (c - φ) / η by linarith) hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at this
    linarith
  have key := le_of_fence (f := fun τ => s τ ^ 2) (f' := fun τ => 2 * s τ * s' τ)
    (B := fun τ => (c - η * (τ - a)) ^ 2) (B' := fun τ => 2 * (c - η * (τ - a)) * (-η))
    (a := a) (b := t)
    (fun τ => by simpa using (hs τ).fun_pow 2)
    (fun τ => by
      have := (((hasDerivAt_id τ).sub_const a).const_mul η).const_sub c |>.fun_pow 2
      simpa [mul_comm, mul_left_comm, mul_assoc] using this)
    (by simp [c, sq_abs])
    (fun τ hτ h => by
      have hφm := hm τ (le_trans hτ.2.le ht)
      have hm0 : 0 ≤ c - η * (τ - a) := le_trans hφ hφm
      have h1 : c - η * (τ - a) ≤ |s τ| := by
        rw [← abs_of_nonneg hm0]; exact sq_le_sq.1 h
      nlinarith [hr τ (le_trans hφm h1), abs_nonneg (s τ)])
    t ⟨hat, le_rfl⟩
  have hm0 : 0 ≤ c - η * (t - a) := le_trans hφ (hm t ht)
  simpa [abs_of_nonneg hm0] using sq_le_sq.1 key

/-- **Reaching, then staying**: under the sliding condition outside the layer (`η > 0`,
`φ ≥ 0`), `|s(t)| ≤ max(|s(a)| − η (t − a), φ)` for every `t ≥ a`; in particular the layer is
reached within `(|s(a)| − φ)/η`. -/
theorem abs_le_max (hs : ∀ τ, HasDerivAt s (s' τ) τ)
    (hr : ∀ τ, φ ≤ |s τ| → s τ * s' τ ≤ -η * |s τ|) (hη : 0 < η) (hφ : 0 ≤ φ) {a t : ℝ}
    (hat : a ≤ t) : |s t| ≤ max (|s a| - η * (t - a)) φ := by
  by_cases h0 : |s a| ≤ φ
  · exact le_max_of_le_right (abs_le_of_layer hs hr hη.le hφ hat h0)
  rw [not_le] at h0
  set T := a + (|s a| - φ) / η
  have hT : a ≤ T := by
    have : 0 ≤ (|s a| - φ) / η := div_nonneg (by linarith) hη.le
    linarith
  by_cases htT : t ≤ T
  · exact le_max_of_le_left (abs_le_reach hs hr hη hφ hat htT)
  rw [not_le] at htT
  refine le_max_of_le_right (abs_le_of_layer hs hr hη.le hφ htT.le ?_)
  have := abs_le_reach hs hr hη hφ hT le_rfl
  have e : η * (T - a) = |s a| - φ := by
    simp only [T, add_sub_cancel_left]; field_simp
  linarith

variable {e : ℝ → ℝ} {lam S : ℝ}

/-- One side of the tracking-error bound: if `ė = s − λ e` and `s ≤ S` on `[a, t]`, then
`e(t) e^{λt} ≤ e(a) e^{λa} + (S/λ)(e^{λt} − e^{λa})`. -/
lemma error_le_aux (he : ∀ τ, HasDerivAt e (s τ - lam * e τ) τ) (hlam : 0 < lam) {a t : ℝ}
    (hat : a ≤ t) (hS : ∀ τ ∈ Icc a t, s τ ≤ S) :
    e t * exp (lam * t) ≤ e a * exp (lam * a) + S / lam * (exp (lam * t) - exp (lam * a)) := by
  have hE : ∀ τ, HasDerivAt (fun x => exp (lam * x)) (exp (lam * τ) * lam) τ := fun τ => by
    simpa using ((hasDerivAt_id τ).const_mul lam).exp
  refine le_of_fence (f := fun τ => e τ * exp (lam * τ)) (f' := fun τ => s τ * exp (lam * τ))
    (B := fun τ => e a * exp (lam * a) + S / lam * (exp (lam * τ) - exp (lam * a)))
    (B' := fun τ => S * exp (lam * τ)) (a := a) (b := t)
    (fun τ => by
      convert (he τ).mul (hE τ) using 1; ring)
    (fun τ => by
      convert ((hE τ).sub_const (exp (lam * a))).const_mul (S / lam) |>.const_add
        (e a * exp (lam * a)) using 1
      field_simp)
    (by simp) (fun τ hτ _ => mul_le_mul_of_nonneg_right (hS τ (Ico_subset_Icc_self hτ))
      (exp_pos _).le) t ⟨hat, le_rfl⟩

/-- **The tracking error**: if `ė = s − λ e` (that is, `s = ė + λ e`) with `λ > 0` and
`|s| ≤ S` on `[a, t]`, then `|e(t)| ≤ |e(a)| e^{−λ(t−a)} + (S/λ)(1 − e^{−λ(t−a)})`. With
`S = φ` after the layer is reached, the error tends to within `φ/λ`. -/
theorem abs_error_le (he : ∀ τ, HasDerivAt e (s τ - lam * e τ) τ) (hlam : 0 < lam)
    {a t : ℝ} (hat : a ≤ t) (hS : ∀ τ ∈ Icc a t, |s τ| ≤ S) :
    |e t| ≤ |e a| * exp (-(lam * (t - a))) + S / lam * (1 - exp (-(lam * (t - a)))) := by
  have h1 := error_le_aux he hlam hat fun τ hτ => (le_abs_self _).trans (hS τ hτ)
  have hne : ∀ τ, HasDerivAt (fun x => -e x) ((-s τ) - lam * (-e τ)) τ := fun τ => by
    convert (he τ).neg using 1; ring
  have h2 := error_le_aux (s := fun τ => -s τ) hne hlam hat fun τ hτ =>
    (neg_le_abs _).trans (hS τ hτ)
  have hx : exp (lam * t) * exp (-(lam * (t - a))) = exp (lam * a) := by
    rw [← exp_add]; congr 1; ring
  have hpos := exp_pos (lam * t)
  rw [abs_le]
  constructor
  · have : -(e t * exp (lam * t)) ≤ |e a| * exp (lam * a) +
        S / lam * (exp (lam * t) - exp (lam * a)) := by
      nlinarith [neg_le_abs (e a), exp_pos (lam * a)]
    have hr : -e t ≤ (|e a| * exp (lam * a) + S / lam * (exp (lam * t) - exp (lam * a))) /
        exp (lam * t) := by
      rw [le_div_iff₀ hpos]; linarith
    convert neg_le.1 hr |>.trans' ?_ using 1
    rw [neg_le_neg_iff]
    apply le_of_eq
    field_simp
    rw [← hx]; ring
  · have : e t * exp (lam * t) ≤ |e a| * exp (lam * a) +
        S / lam * (exp (lam * t) - exp (lam * a)) := by
      nlinarith [le_abs_self (e a), exp_pos (lam * a)]
    rw [← le_div_iff₀ hpos] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    rw [← hx]; ring

/-- **The error never exceeds `max(|e(a)|, S/λ)`** while `|s| ≤ S` (`S ≥ 0`): the bound of
`abs_error_le` is a weighted mean of the two. -/
theorem abs_error_le_max (he : ∀ τ, HasDerivAt e (s τ - lam * e τ) τ) (hlam : 0 < lam)
    {a t : ℝ} (hat : a ≤ t) (hS : ∀ τ ∈ Icc a t, |s τ| ≤ S) :
    |e t| ≤ max |e a| (S / lam) := by
  refine (abs_error_le he hlam hat hS).trans ?_
  set w := exp (-(lam * (t - a)))
  have hw0 : 0 ≤ w := (exp_pos _).le
  have hw1 : w ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  nlinarith [le_max_left |e a| (S / lam), le_max_right |e a| (S / lam)]

/-- The numbers of a sliding-mode design, as exact rationals: the bound `F` on the model error,
the margin `η`, the switching gain `k`, the boundary layer `φ`, the surface slope `λ` (`lam`),
bounds `s0` and `e0` on the initial `|s|` and `|e|`, and the claimed reaching time and peak
error. -/
structure Design where
  /-- Bound on the model error `|d|`. -/
  F : ℚ
  /-- Reaching margin `η`. -/
  eta : ℚ
  /-- Switching gain `k`. -/
  k : ℚ
  /-- Boundary layer `φ` (`0`: ideal switching). -/
  phi : ℚ
  /-- Surface slope `λ` in `s = ė + λ e`. -/
  lam : ℚ
  /-- Bound on the initial `|s(0)|`. -/
  s0 : ℚ
  /-- Bound on the initial `|e(0)|`. -/
  e0 : ℚ
  /-- Claimed time by which `|s| ≤ φ`. -/
  reach : ℚ
  /-- Claimed bound on `|e(t)|` for all `t ≥ 0`. -/
  peak : ℚ

namespace Design

/-- A valid design: `F ≥ 0`, `η > 0`, `φ ≥ 0`, `λ > 0`, `k ≥ F + η`, `s0, e0 ≥ 0`,
`reach ≥ max(0, (s0 − φ)/η)` and `peak ≥ max(e0, max(s0, φ)/λ)`. -/
def Valid (D : Design) : Prop :=
  0 ≤ D.F ∧ 0 < D.eta ∧ 0 ≤ D.phi ∧ 0 < D.lam ∧ D.F + D.eta ≤ D.k ∧ 0 ≤ D.s0 ∧ 0 ≤ D.e0 ∧
    0 ≤ D.reach ∧ D.s0 - D.phi ≤ D.eta * D.reach ∧ D.e0 ≤ D.peak ∧
    max D.s0 D.phi ≤ D.lam * D.peak

instance (D : Design) : Decidable D.Valid := by unfold Valid; infer_instance

variable {D : Design} {s d c e : ℝ → ℝ}

/-- **The sliding variable reaches the layer by `reach`**: for every model error `|d| ≤ F` and
every switching term with `s c ≥ k |s|` outside the layer, if `ṡ = d − c` and
`|s(0)| ≤ s0`, then `|s(t)| ≤ φ` for all `t ≥ reach`. -/
theorem Valid.reach_le (h : D.Valid) (hs : ∀ τ, HasDerivAt s (d τ - c τ) τ)
    (hd : ∀ τ, |d τ| ≤ D.F) (hc : ∀ τ, (D.phi : ℝ) ≤ |s τ| → D.k * |s τ| ≤ s τ * c τ)
    (h0 : |s 0| ≤ D.s0) {t : ℝ} (ht : (D.reach : ℝ) ≤ t) : |s t| ≤ D.phi := by
  obtain ⟨hF, hη, hφ, -, hk, -, -, hr0, hreach, -⟩ := h
  have hk' : (D.F : ℝ) + D.eta ≤ D.k := by exact_mod_cast hk
  have hr : ∀ τ, (D.phi : ℝ) ≤ |s τ| → s τ * (d τ - c τ) ≤ -(D.eta : ℝ) * |s τ| :=
    fun τ hτ => sliding_condition (hd τ) (hc τ hτ) hk'
  have hr0' : (0 : ℝ) ≤ D.reach := by exact_mod_cast hr0
  have hreach' : (D.s0 : ℝ) - D.phi ≤ D.eta * D.reach := by exact_mod_cast hreach
  have := abs_le_max hs hr (by exact_mod_cast hη) (by exact_mod_cast hφ) (hr0'.trans ht)
  refine this.trans (max_le ?_ le_rfl)
  have : (D.eta : ℝ) * D.reach ≤ D.eta * t :=
    mul_le_mul_of_nonneg_left ht (by exact_mod_cast hη.le)
  simp only [sub_zero]
  linarith

/-- **The tracking error never exceeds `peak`**: under the same hypotheses, with `ė = s − λ e`
(that is, `s = ė + λ e`) and `|e(0)| ≤ e0`, `|e(t)| ≤ peak` for all `t ≥ 0`. -/
theorem Valid.error_le (h : D.Valid) (hs : ∀ τ, HasDerivAt s (d τ - c τ) τ)
    (hd : ∀ τ, |d τ| ≤ D.F) (hc : ∀ τ, (D.phi : ℝ) ≤ |s τ| → D.k * |s τ| ≤ s τ * c τ)
    (h0 : |s 0| ≤ D.s0) (he : ∀ τ, HasDerivAt e (s τ - D.lam * e τ) τ) (he0 : |e 0| ≤ D.e0)
    {t : ℝ} (ht : 0 ≤ t) : |e t| ≤ D.peak := by
  obtain ⟨hF, hη, hφ, hl, hk, -, -, -, -, hpe, hpl⟩ := h
  have hk' : (D.F : ℝ) + D.eta ≤ D.k := by exact_mod_cast hk
  have hr : ∀ τ, (D.phi : ℝ) ≤ |s τ| → s τ * (d τ - c τ) ≤ -(D.eta : ℝ) * |s τ| :=
    fun τ hτ => sliding_condition (hd τ) (hc τ hτ) hk'
  have hl' : (0 : ℝ) < D.lam := by exact_mod_cast hl
  have hS : ∀ τ ∈ Icc (0 : ℝ) t, |s τ| ≤ max (D.s0 : ℝ) D.phi := fun τ hτ => by
    refine (abs_le_max hs hr (by exact_mod_cast hη) (by exact_mod_cast hφ) hτ.1).trans
      (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ D.eta * (τ - 0) :=
      mul_nonneg (by exact_mod_cast hη.le) (by linarith [hτ.1])
    linarith
  refine (abs_error_le_max he hl' ht hS).trans (max_le (he0.trans (by exact_mod_cast hpe)) ?_)
  rw [div_le_iff₀ hl', mul_comm]
  exact_mod_cast hpl

end Design

end SlidingMode

end Englib
