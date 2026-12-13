/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The divergence theorem on a triangle

For a field `(F, G)` on a closed triangle, the integral of `∂F/∂x + ∂G/∂y` over the triangle
equals the flow of `(F, G)` out through its three sides. Each side, from corner `P` to corner `Q`
(corners counterclockwise), gives `∫₀¹ (F (Q.2 − P.2) − G (Q.1 − P.1))` along it, at the point
`P + t (Q − P)`.

The field must be continuous on the closed triangle and differentiable inside it, with
integrable derivatives. Its derivatives need not be bounded or continuous up to the sides.

The proof: first on the reference triangle `0 ≤ s, 0 ≤ t, s + t ≤ 1`, by slicing it into lines
(Fubini) and the fundamental theorem of calculus on each line. Then on any triangle, through the
linear map from the reference triangle, with Mathlib's change of variables and the Piola
transform of the field.

## Main definitions

* `DivTri.T0`: the reference triangle. `DivTri.tri`: the triangle with three given corners.
* `DivTri.side`: the flow out through one side.

## Main statements

* `DivTri.integral_div_ref`: the theorem on the reference triangle.
* `DivTri.integral_div_tri`: **the divergence theorem on a triangle**.

## Summary

- Contents: the divergence theorem on a triangle
- Results: **the flow out through the three sides equals the integral of the divergence**, for any
  triangle; the derivatives need only be integrable
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Englib

namespace DivTri

/-- The reference triangle: `0 ≤ s`, `0 ≤ t`, `s + t ≤ 1`. -/
def T0 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The inside of the reference triangle. -/
def T0o : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma T0_closed : IsClosed T0 :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

lemma T0_meas : MeasurableSet T0 := T0_closed.measurableSet

lemma T0_compact : IsCompact T0 := by
  refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1))).of_isClosed_subset T0_closed ?_
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

lemma swap_mem {p : ℝ × ℝ} : p.swap ∈ T0 ↔ p ∈ T0 := by
  simp only [T0, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩

/-- On the line at height `s ∈ (0, 1]`, the reference triangle is `0 ≤ t ≤ 1 − s`; except at
`t = 0`, this is `t ∈ (0, 1 − s]`. -/
lemma slice_ind {g : ℝ × ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∫ t, T0.indicator g (s, t) = ∫ t in (0 : ℝ)..(1 - s), g (s, t) := by
  rw [intervalIntegral.integral_of_le (by linarith [hs.2]), ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with t ht
  by_cases h : 0 < t ∧ t ≤ 1 - s
  · have m1 : (s, t) ∈ T0 := ⟨hs.1.le, h.1.le, by linarith [h.2]⟩
    rw [indicator_of_mem m1, indicator_of_mem (show t ∈ Ioc 0 (1 - s) from h)]
  · have m2 : t ∉ Ioc 0 (1 - s) := h
    have m1 : (s, t) ∉ T0 := by
      rintro ⟨_, h2, h3⟩
      exact h ⟨lt_of_le_of_ne h2 (Ne.symm ht), by linarith⟩
    rw [indicator_of_notMem m1, indicator_of_notMem m2]

/-- **Slicing the reference triangle**: `∫ g = ∫₀¹ ∫₀^{1−s} g(s, t) dt ds`. -/
lemma slice {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g T0) :
    ∫ p in T0, g p = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g (s, t) := by
  have hi : Integrable (T0.indicator g) := (integrable_indicator_iff T0_meas).2 hg
  rw [← integral_indicator T0_meas, Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hi),
    intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with s hs0
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hs]
    exact slice_ind hs
  · rw [indicator_of_notMem hs]
    have : ∀ t, T0.indicator g (s, t) = 0 := fun t => by
      refine indicator_of_notMem ?_ _
      rintro ⟨h1, h2, h3⟩
      exact hs ⟨lt_of_le_of_ne h1 (Ne.symm hs0), by linarith⟩
    simp [this]

/-- The integral over the reference triangle does not change when the two coordinates swap. -/
lemma integral_swap {g : ℝ × ℝ → ℝ} :
    ∫ p in T0, g p.swap = ∫ p in T0, g p := by
  rw [← integral_indicator T0_meas, ← integral_indicator T0_meas]
  have e : T0.indicator (fun p => g p.swap) = fun p => T0.indicator g p.swap := by
    funext p
    by_cases h : p ∈ T0
    · rw [indicator_of_mem h, indicator_of_mem (swap_mem.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (swap_mem.1 h'))]
  rw [e, Measure.volume_eq_prod, integral_prod_swap]

/-- Swapping the coordinates keeps a function integrable on the reference triangle. -/
lemma int_swap {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g T0) :
    IntegrableOn (fun p => g p.swap) T0 := by
  rw [← integrable_indicator_iff T0_meas]
  have e : T0.indicator (fun p => g p.swap) = fun p => T0.indicator g p.swap := by
    funext p
    by_cases h : p ∈ T0
    · rw [indicator_of_mem h, indicator_of_mem (swap_mem.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (swap_mem.1 h'))]
  rw [e, Measure.volume_eq_prod]
  have h := (integrable_indicator_iff T0_meas).2 hg
  rw [Measure.volume_eq_prod] at h
  exact h.swap

/-- On almost every line `s = constant` with `0 < s < 1`, a function integrable on the reference
triangle is integrable along the line. -/
lemma slice_int {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g T0) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo (0 : ℝ) 1 →
      IntervalIntegrable (fun t => g (s, t)) volume 0 (1 - s) := by
  have hi : Integrable (T0.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff T0_meas).2 hg
  filter_upwards [hi.prod_right_ae] with s hs h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [h.2])]
  refine hs.integrableOn.congr_fun (fun t ht => ?_) measurableSet_Ioc
  exact indicator_of_mem (show (s, t) ∈ T0 from ⟨h.1.le, ht.1.le, by linarith [ht.2]⟩) _

/-- The `t` part on the reference triangle: `∫ ∂W/∂t = ∫₀¹ (W(s, 1 − s) − W(s, 0)) ds`. -/
lemma part_t {W Wt : ℝ × ℝ → ℝ} (hc : ContinuousOn W T0)
    (hd : ∀ p ∈ T0o, HasDerivAt (fun t => W (p.1, t)) (Wt p) p.2) (hi : IntegrableOn Wt T0) :
    ∫ p in T0, Wt p = ∫ s in (0 : ℝ)..1, (W (s, 1 - s) - W (s, 0)) := by
  rw [slice hi]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [slice_int hi, h1] with s hs hs1 hu
  rw [uIoc_of_le zero_le_one] at hu
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, lt_of_le_of_ne hu.2 hs1⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hs'.2]) ?_
    (fun t ht => by simpa using hd (s, t) ⟨hs'.1, ht.1, by linarith [ht.2]⟩) (hs hs')
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
    fun t ht => ⟨hs'.1.le, ht.1, by linarith [ht.2]⟩

lemma cont_line {W : ℝ × ℝ → ℝ} (hc : ContinuousOn W T0) {f : ℝ → ℝ × ℝ} (hf : Continuous f)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ T0) : IntervalIntegrable (fun t => W (f t)) volume 0 1 :=
  (hc.comp hf.continuousOn fun t ht => hm t ht).intervalIntegrable_of_Icc zero_le_one

/-- **The divergence theorem on the reference triangle.** The three sides give, in order: the
long side from `(1, 0)` to `(0, 1)`, the bottom side and the left side. -/
theorem integral_div_ref {W1 W2 W1s W2t : ℝ × ℝ → ℝ} (c1 : ContinuousOn W1 T0)
    (c2 : ContinuousOn W2 T0)
    (d1 : ∀ p ∈ T0o, HasDerivAt (fun s => W1 (s, p.2)) (W1s p) p.1)
    (d2 : ∀ p ∈ T0o, HasDerivAt (fun t => W2 (p.1, t)) (W2t p) p.2)
    (i1 : IntegrableOn W1s T0) (i2 : IntegrableOn W2t T0) :
    ∫ p in T0, (W1s p + W2t p) =
      (∫ t in (0 : ℝ)..1, (W1 (1 - t, t) + W2 (1 - t, t))) - (∫ t in (0 : ℝ)..1, W2 (t, 0)) -
        ∫ t in (0 : ℝ)..1, W1 (0, t) := by
  rw [integral_add i1 i2]
  -- The `s` part, by swapping the coordinates.
  have e1 : ∫ p in T0, W1s p = ∫ s in (0 : ℝ)..1, (W1 (1 - s, s) - W1 (0, s)) := by
    rw [← integral_swap]
    have c1' : ContinuousOn (fun p : ℝ × ℝ => W1 p.swap) T0 :=
      c1.comp continuous_swap.continuousOn fun p hp => swap_mem.2 hp
    exact part_t c1' (fun p hp => d1 p.swap ⟨hp.2.1, hp.1, by
      simp only [Prod.fst_swap, Prod.snd_swap]; linarith [hp.2.2]⟩) (int_swap i1)
  have L1 := cont_line c1 (f := fun t => (1 - t, t)) (by fun_prop)
    fun t ht => ⟨by linarith [ht.2], ht.1, by linarith⟩
  have L2 := cont_line c1 (f := fun t => (0, t)) (by fun_prop)
    fun t ht => ⟨le_rfl, ht.1, by linarith [ht.2]⟩
  have L3 := cont_line c2 (f := fun t => (t, 1 - t)) (by fun_prop)
    fun t ht => ⟨ht.1, by linarith [ht.2], by linarith⟩
  have L4 := cont_line c2 (f := fun t => (t, 0)) (by fun_prop)
    fun t ht => ⟨ht.1, le_rfl, by linarith [ht.2]⟩
  have L5 := cont_line c2 (f := fun t => (1 - t, t)) (by fun_prop)
    fun t ht => ⟨by linarith [ht.2], ht.1, by linarith⟩
  have e3 : ∫ s in (0 : ℝ)..1, W2 (s, 1 - s) = ∫ t in (0 : ℝ)..1, W2 (1 - t, t) := by
    have := intervalIntegral.integral_comp_sub_left (fun t => W2 (1 - t, t)) (1 : ℝ)
      (a := 0) (b := 1)
    simp only [sub_sub_cancel, sub_zero, sub_self] at this
    exact this
  rw [e1, part_t c2 d2 i2, intervalIntegral.integral_sub L1 L2,
    intervalIntegral.integral_sub L3 L4, intervalIntegral.integral_add L1 L5, e3]
  ring

/-! ### Any triangle -/

/-- Area on the plane is a Haar measure (as in Mathlib's polar coordinates; needed to see
through `volume = volume.prod volume`). -/
local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The linear map `(s, t) ↦ (a s + b t, c s + d t)`. -/
noncomputable def L (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma L_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    L a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  simp [L]

lemma det_L (a b c d : ℝ) : (L a b c d).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, L, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]

/-- The map from the reference triangle to the triangle with corners `P0`, `P1`, `P2`:
`(s, t) ↦ P0 + s (P1 − P0) + t (P2 − P0)`. -/
noncomputable def phi (P0 P1 P2 : ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  P0 + L (P1.1 - P0.1) (P2.1 - P0.1) (P1.2 - P0.2) (P2.2 - P0.2) q

lemma phi_apply (P0 P1 P2 q : ℝ × ℝ) : phi P0 P1 P2 q =
    (P0.1 + (P1.1 - P0.1) * q.1 + (P2.1 - P0.1) * q.2,
      P0.2 + (P1.2 - P0.2) * q.1 + (P2.2 - P0.2) * q.2) := by
  rw [phi, L_apply]
  ext <;> simp <;> ring

/-- Twice the signed area of the triangle: positive when the corners go counterclockwise. -/
def J (P0 P1 P2 : ℝ × ℝ) : ℝ :=
  (P1.1 - P0.1) * (P2.2 - P0.2) - (P2.1 - P0.1) * (P1.2 - P0.2)

/-- The closed triangle with corners `P0`, `P1`, `P2`. -/
noncomputable def tri (P0 P1 P2 : ℝ × ℝ) : Set (ℝ × ℝ) := phi P0 P1 P2 '' T0

/-- The inside of the triangle. -/
noncomputable def triO (P0 P1 P2 : ℝ × ℝ) : Set (ℝ × ℝ) := phi P0 P1 P2 '' T0o

/-- The flow of `(F, G)` out through the side from `P` to `Q` of a triangle whose corners go
counterclockwise: `∫₀¹ (F (Q.2 − P.2) − G (Q.1 − P.1))` at `P + t (Q − P)`. -/
noncomputable def side (F G : ℝ × ℝ → ℝ) (P Q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (F (P + t • (Q - P)) * (Q.2 - P.2) - G (P + t • (Q - P)) * (Q.1 - P.1))

lemma phi_cont (P0 P1 P2 : ℝ × ℝ) : Continuous (phi P0 P1 P2) :=
  continuous_const.add (L _ _ _ _).continuous

lemma hasFDerivAt_phi (P0 P1 P2 q : ℝ × ℝ) :
    HasFDerivAt (phi P0 P1 P2) (L (P1.1 - P0.1) (P2.1 - P0.1) (P1.2 - P0.2) (P2.2 - P0.2)) q :=
  (L _ _ _ _).hasFDerivAt.const_add P0

lemma phi_inj {P0 P1 P2 : ℝ × ℝ} (hJ : J P0 P1 P2 ≠ 0) : Function.Injective (phi P0 P1 P2) := by
  intro p q h
  rw [phi_apply, phi_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : J P0 P1 P2 * (p.1 - q.1) = 0 := by
    simp only [J]; linear_combination (P2.2 - P0.2) * h1 - (P2.1 - P0.1) * h2
  have e2 : J P0 P1 P2 * (p.2 - q.2) = 0 := by
    simp only [J]; linear_combination (P1.1 - P0.1) * h2 - (P1.2 - P0.2) * h1
  have := (mul_eq_zero.1 e1).resolve_left hJ
  have := (mul_eq_zero.1 e2).resolve_left hJ
  ext <;> linarith

/-- A linear form on the plane, by its values on `(1, 0)` and `(0, 1)`. -/
lemma clm_apply (ℓ : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) : ℓ (u, v) = u * ℓ (1, 0) + v * ℓ (0, 1) := by
  have : ((u, v) : ℝ × ℝ) = u • (1, 0) + v • (0, 1) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The line `s ↦ φ(s, t)` has slope `(P1 − P0)`; the line `t ↦ φ(s, t)` has slope `P2 − P0`. -/
lemma hasDerivAt_phi_s (P0 P1 P2 : ℝ × ℝ) (s t : ℝ) :
    HasDerivAt (fun s => phi P0 P1 P2 (s, t)) (P1.1 - P0.1, P1.2 - P0.2) s := by
  have h := (hasFDerivAt_phi P0 P1 P2 (s, t)).comp_hasDerivAt s
    (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t))
  rw [L_apply] at h
  convert h using 1 <;> first | rfl | simp

lemma hasDerivAt_phi_t (P0 P1 P2 : ℝ × ℝ) (s t : ℝ) :
    HasDerivAt (fun t => phi P0 P1 P2 (s, t)) (P2.1 - P0.1, P2.2 - P0.2) t := by
  have h := (hasFDerivAt_phi P0 P1 P2 (s, t)).comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t))
  rw [L_apply] at h
  convert h using 1 <;> first | rfl | simp

/-- A function integrable on the triangle, carried to the reference triangle. -/
lemma int_pull {P0 P1 P2 : ℝ × ℝ} (hJ : J P0 P1 P2 ≠ 0) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (tri P0 P1 P2)) : IntegrableOn (fun q => g (phi P0 P1 P2 q)) T0 := by
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume T0_meas
    (fun q _ => (hasFDerivAt_phi P0 P1 P2 q).hasFDerivWithinAt) (phi_inj hJ).injOn g).1 hg
  have hd : (P1.1 - P0.1) * (P2.2 - P0.2) - (P2.1 - P0.1) * (P1.2 - P0.2) = J P0 P1 P2 := rfl
  rw [det_L, hd] at h
  have h' : IntegrableOn (fun q => (|J P0 P1 P2|)⁻¹ * (|J P0 P1 P2| • g (phi P0 P1 P2 q))) T0 :=
    h.const_mul _
  refine h'.congr_fun (fun q _ => ?_) T0_meas
  simp only [smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hJ), one_mul]

/-- **The divergence theorem on a triangle.** For corners `P0`, `P1`, `P2` counterclockwise, a
field `(F, G)` continuous on the closed triangle, differentiable inside it with integrable
partial derivatives: `∫ (∂F/∂x + ∂G/∂y)` over the triangle is the flow out through its three
sides. The derivatives may blow up near the sides and corners, as long as they stay integrable;
`F` and `G` must stay continuous up to them. -/
theorem integral_div_tri {P0 P1 P2 : ℝ × ℝ} (hJ : 0 < J P0 P1 P2) {F G : ℝ × ℝ → ℝ}
    {F' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (cF : ContinuousOn F (tri P0 P1 P2))
    (cG : ContinuousOn G (tri P0 P1 P2)) (dF : ∀ p ∈ triO P0 P1 P2, HasFDerivAt F (F' p) p)
    (dG : ∀ p ∈ triO P0 P1 P2, HasFDerivAt G (G' p) p)
    (iF1 : IntegrableOn (fun p => F' p (1, 0)) (tri P0 P1 P2))
    (iF2 : IntegrableOn (fun p => F' p (0, 1)) (tri P0 P1 P2))
    (iG1 : IntegrableOn (fun p => G' p (1, 0)) (tri P0 P1 P2))
    (iG2 : IntegrableOn (fun p => G' p (0, 1)) (tri P0 P1 P2)) :
    ∫ p in tri P0 P1 P2, (F' p (1, 0) + G' p (0, 1)) =
      side F G P0 P1 + side F G P1 P2 + side F G P2 P0 := by
  set φ := phi P0 P1 P2 with hφ
  set a := P1.1 - P0.1
  set b := P2.1 - P0.1
  set c := P1.2 - P0.2
  set d := P2.2 - P0.2
  have hJ' : J P0 P1 P2 = a * d - b * c := rfl
  -- 1. Change of variables.
  have cov := integral_image_eq_integral_abs_det_fderiv_smul volume T0_meas
    (fun q _ => (hasFDerivAt_phi P0 P1 P2 q).hasFDerivWithinAt) (phi_inj hJ.ne').injOn
    (fun p => F' p (1, 0) + G' p (0, 1))
  rw [det_L, ← hJ', abs_of_pos hJ] at cov
  rw [tri, cov]
  -- 2. The Piola transform of the field.
  let W1 : ℝ × ℝ → ℝ := fun q => d * F (φ q) - b * G (φ q)
  let W2 : ℝ × ℝ → ℝ := fun q => -c * F (φ q) + a * G (φ q)
  let W1s : ℝ × ℝ → ℝ := fun q => d * F' (φ q) (a, c) - b * G' (φ q) (a, c)
  let W2t : ℝ × ℝ → ℝ := fun q => -c * F' (φ q) (b, d) + a * G' (φ q) (b, d)
  have hmap : ∀ q ∈ T0, φ q ∈ tri P0 P1 P2 := fun q hq => mem_image_of_mem _ hq
  have hmapO : ∀ q ∈ T0o, φ q ∈ triO P0 P1 P2 := fun q hq => mem_image_of_mem _ hq
  have cF' := cF.comp (phi_cont P0 P1 P2).continuousOn hmap
  have cG' := cG.comp (phi_cont P0 P1 P2).continuousOn hmap
  have c1 : ContinuousOn W1 T0 := (continuousOn_const.mul cF').sub (continuousOn_const.mul cG')
  have c2 : ContinuousOn W2 T0 := (continuousOn_const.mul cF').add (continuousOn_const.mul cG')
  have d1 : ∀ q ∈ T0o, HasDerivAt (fun s => W1 (s, q.2)) (W1s q) q.1 := fun q hq => by
    have hF := (dF _ (hmapO q hq)).comp_hasDerivAt q.1 (hasDerivAt_phi_s P0 P1 P2 q.1 q.2)
    have hG := (dG _ (hmapO q hq)).comp_hasDerivAt q.1 (hasDerivAt_phi_s P0 P1 P2 q.1 q.2)
    exact (HasDerivAt.const_mul d hF).sub (HasDerivAt.const_mul b hG)
  have d2 : ∀ q ∈ T0o, HasDerivAt (fun t => W2 (q.1, t)) (W2t q) q.2 := fun q hq => by
    have hF := (dF _ (hmapO q hq)).comp_hasDerivAt q.2 (hasDerivAt_phi_t P0 P1 P2 q.1 q.2)
    have hG := (dG _ (hmapO q hq)).comp_hasDerivAt q.2 (hasDerivAt_phi_t P0 P1 P2 q.1 q.2)
    exact (HasDerivAt.const_mul (-c) hF).add (HasDerivAt.const_mul a hG)
  have pF1 := int_pull hJ.ne' iF1
  have pF2 := int_pull hJ.ne' iF2
  have pG1 := int_pull hJ.ne' iG1
  have pG2 := int_pull hJ.ne' iG2
  have i1 : IntegrableOn W1s T0 := by
    have h : IntegrableOn (fun q => d * (a * F' (φ q) (1, 0) + c * F' (φ q) (0, 1)) -
        b * (a * G' (φ q) (1, 0) + c * G' (φ q) (0, 1))) T0 :=
      (((pF1.const_mul a).add (pF2.const_mul c)).const_mul d).sub
        (((pG1.const_mul a).add (pG2.const_mul c)).const_mul b)
    refine h.congr_fun (fun q _ => ?_) T0_meas
    simp only [W1s, clm_apply (F' _) a c, clm_apply (G' _) a c]
  have i2 : IntegrableOn W2t T0 := by
    have h : IntegrableOn (fun q => -c * (b * F' (φ q) (1, 0) + d * F' (φ q) (0, 1)) +
        a * (b * G' (φ q) (1, 0) + d * G' (φ q) (0, 1))) T0 :=
      (((pF1.const_mul b).add (pF2.const_mul d)).const_mul (-c)).add
        (((pG1.const_mul b).add (pG2.const_mul d)).const_mul a)
    refine h.congr_fun (fun q _ => ?_) T0_meas
    simp only [W2t, clm_apply (F' _) b d, clm_apply (G' _) b d]
  have key : ∫ q in T0, J P0 P1 P2 • (F' (phi P0 P1 P2 q) (1, 0) + G' (phi P0 P1 P2 q) (0, 1)) =
      ∫ q in T0, (W1s q + W2t q) := by
    refine setIntegral_congr_fun T0_meas fun q _ => ?_
    simp only [W1s, W2t, smul_eq_mul, hJ', ← hφ, clm_apply (F' _) a c, clm_apply (G' _) a c,
      clm_apply (F' _) b d, clm_apply (G' _) b d]
    ring
  rw [key, integral_div_ref c1 c2 d1 d2 i1 i2]
  -- 3. The three sides.
  have pt : ∀ s t : ℝ, φ (s, t) = (P0.1 + a * s + b * t, P0.2 + c * s + d * t) := fun s t => by
    rw [hφ, phi_apply]
  have s01 : side F G P0 P1 = -∫ t in (0 : ℝ)..1, W2 (t, 0) := by
    rw [side, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : P0 + t • (P1 - P0) = φ (t, 0) := by rw [pt]; ext <;> simp <;> ring
    simp only [W2, e]
    ring
  have s12 : side F G P1 P2 = ∫ t in (0 : ℝ)..1, (W1 (1 - t, t) + W2 (1 - t, t)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : P1 + t • (P2 - P1) = φ (1 - t, t) := by rw [pt]; ext <;> simp <;> ring
    simp only [W1, W2, e]
    ring
  have s20 : side F G P2 P0 = -∫ t in (0 : ℝ)..1, W1 (0, t) := by
    have e3 := intervalIntegral.integral_comp_sub_left (fun t => W1 (0, t)) (1 : ℝ)
      (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at e3
    rw [← e3, side, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e : P2 + t • (P0 - P2) = φ (0, 1 - t) := by rw [pt]; ext <;> simp <;> ring
    simp only [W1, e]
    ring
  rw [s01, s12, s20]
  ring

end DivTri

end Englib
