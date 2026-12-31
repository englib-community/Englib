/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.DivTri
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The divergence theorem on a tetrahedron

For a field `V = (V₀, V₁, V₂)` on a closed tetrahedron, the integral of
`∂V₀/∂x + ∂V₁/∂y + ∂V₂/∂z` over the tetrahedron equals the flow of `V` out through its four faces.
A face with corners `P`, `Q`, `R` is followed by the points `P + s (Q − P) + t (R − P)`, with
`(s, t)` in the reference triangle `DivTri.T0`; the flow through it is the integral over `(s, t)`
of `V · ((Q − P) × (R − P))`. The order of the corners says which way is out.

The field must be continuous on the closed tetrahedron and differentiable inside it, with
integrable derivatives. Its derivatives need not be bounded or continuous up to the faces.

The proof goes as in the plane (`Englib.Core.FiniteElement.DivTri`): first on the reference
tetrahedron `0 ≤ x, y, z` and `x + y + z ≤ 1`, by slicing it into lines (Fubini) and the
fundamental theorem of calculus on each line; then on any tetrahedron, through the affine map from
the reference one and the Piola transform of the field.

## Main definitions

* `DivTet.K0`: the reference tetrahedron. `DivTet.tet`: the tetrahedron with four given corners.
* `DivTet.face`: the flow out through one face.

## Main statements

* `DivTet.face_rot`, `DivTet.face_swap`: going around the corners of a face does not change the
  flow, and exchanging two of them changes its sign.
* `DivTet.integral_div_tet`: **the divergence theorem on a tetrahedron**.

## Summary

- Contents: the divergence theorem on a tetrahedron
- Results: **the flow out through the four faces equals the integral of the divergence**, for any
  tetrahedron; the derivatives need only be integrable
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Englib

namespace DivTet

open DivTri (T0 T0_meas T0_compact)

/-- A point or a vector in space, as `(x, (y, z))`. -/
abbrev P3 := ℝ × ℝ × ℝ

/-- The three directions. -/
def E : Fin 3 → P3 := ![(1, (0, 0)), (0, (1, 0)), (0, (0, 1))]

/-- The reference tetrahedron: `0 ≤ x`, `0 ≤ y`, `0 ≤ z`, `x + y + z ≤ 1`. -/
def K0 : Set P3 := {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}

/-- The inside of the reference tetrahedron. -/
def K0o : Set P3 := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1}

lemma K0_closed : IsClosed K0 := by
  have h1 : IsClosed {p : P3 | 0 ≤ p.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : P3 | 0 ≤ p.2.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : P3 | 0 ≤ p.2.2} := isClosed_le (by fun_prop) (by fun_prop)
  have h4 : IsClosed {p : P3 | p.1 + p.2.1 + p.2.2 ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter (h3.inter h4))

lemma K0_meas : MeasurableSet K0 := K0_closed.measurableSet

lemma K0_compact : IsCompact K0 := by
  refine (isCompact_Icc (a := ((0 : ℝ), ((0 : ℝ), (0 : ℝ)))) (b := (1, (1, 1)))).of_isClosed_subset
    K0_closed ?_
  rintro p ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h1, ⟨h2, h3⟩⟩, ⟨by linarith, ⟨by linarith, by linarith⟩⟩⟩

/-- **Slicing the reference tetrahedron** into lines along `x`. -/
lemma slice {g : P3 → ℝ} (hg : IntegrableOn g K0) :
    ∫ p in K0, g p = ∫ v in T0, ∫ x in (0 : ℝ)..(1 - v.1 - v.2), g (x, v) := by
  have hi : Integrable (K0.indicator g) := (integrable_indicator_iff K0_meas).2 hg
  rw [← integral_indicator K0_meas, Measure.volume_eq_prod,
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hi), ← integral_indicator T0_meas]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ T0
  · obtain ⟨v1, v2, v3⟩ := id hv
    simp only [indicator_of_mem hv]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    by_cases h : 0 < x ∧ x ≤ 1 - v.1 - v.2
    · have m1 : (x, v) ∈ K0 := ⟨h.1.le, v1, v2, by simp only; linarith [h.2]⟩
      rw [indicator_of_mem m1, indicator_of_mem (show x ∈ Ioc 0 (1 - v.1 - v.2) from h)]
    · have m2 : x ∉ Ioc 0 (1 - v.1 - v.2) := h
      have m1 : (x, v) ∉ K0 := by
        rintro ⟨h1, _, _, h4⟩
        simp only at h1 h4
        exact h ⟨lt_of_le_of_ne h1 (Ne.symm hx), by linarith⟩
      rw [indicator_of_notMem m1, indicator_of_notMem m2]
  · simp only [indicator_of_notMem hv]
    have : ∀ x, K0.indicator g (x, v) = 0 := fun x => by
      refine indicator_of_notMem ?_ _
      rintro ⟨h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4
      exact hv ⟨h2, h3, by linarith⟩
    simp [this]

/-- On almost every line along `x`, a function integrable on the reference tetrahedron is
integrable along the line. -/
lemma slice_int {g : P3 → ℝ} (hg : IntegrableOn g K0) :
    ∀ᵐ v ∂(volume : Measure (ℝ × ℝ)), v ∈ T0 →
      IntervalIntegrable (fun x => g (x, v)) volume 0 (1 - v.1 - v.2) := by
  have hi : Integrable (K0.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff K0_meas).2 hg
  filter_upwards [hi.prod_left_ae] with v hv h
  obtain ⟨h1, h2, h3⟩ := h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine hv.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioc
  exact indicator_of_mem
    (show (x, v) ∈ K0 from ⟨hx.1.le, h1, h2, by simp only; linarith [hx.2]⟩) _

/-- The `x` part on the reference tetrahedron:
`∫ ∂W/∂x = ∫ (W(1 − s − t, s, t) − W(0, s, t))` over the reference triangle. -/
lemma part_x {W Wx : P3 → ℝ} (hc : ContinuousOn W K0)
    (hd : ∀ p ∈ K0o, HasDerivAt (fun x => W (x, p.2)) (Wx p) p.1) (hi : IntegrableOn Wx K0) :
    ∫ p in K0, Wx p = ∫ v in T0, (W (1 - v.1 - v.2, v) - W (0, v)) := by
  rw [slice hi]
  refine setIntegral_congr_ae T0_meas ?_
  have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by rw [ae_iff]; simp
  have a1 : ∀ᵐ v ∂(volume : Measure (ℝ × ℝ)), v.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae h0
  have a2 : ∀ᵐ v ∂(volume : Measure (ℝ × ℝ)), v.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae h0
  filter_upwards [slice_int hi, a1, a2] with v hv n1 n2 hT
  obtain ⟨h1, h2, h3⟩ := id hT
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => W (x, v))
    (by linarith) ?_ (fun x hx => ?_) (hv hT)
  · refine hc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ?_
    exact ⟨hx.1, h1, h2, by simp only; linarith [hx.2]⟩
  · exact hd (x, v) ⟨hx.1, lt_of_le_of_ne h1 (Ne.symm n1), lt_of_le_of_ne h2 (Ne.symm n2),
      by simp only; linarith [hx.2]⟩

/-! ### Affine maps of space -/

/-- Volume in space is a Haar measure (needed to see through `volume = volume.prod volume`). -/
local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Volume in space is a Haar measure. -/
local instance : Measure.IsAddHaarMeasure (volume : Measure P3) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The vector product `A × B`. -/
def cross (A B : P3) : P3 :=
  (A.2.1 * B.2.2 - A.2.2 * B.2.1, (A.2.2 * B.1 - A.1 * B.2.2, A.1 * B.2.1 - A.2.1 * B.1))

/-- The determinant of three vectors, `A · (B × C)`. -/
def det3 (A B C : P3) : ℝ :=
  A.1 * (cross B C).1 + A.2.1 * (cross B C).2.1 + A.2.2 * (cross B C).2.2

/-- The linear map `(x, y, z) ↦ x A + y B + z C`. -/
noncomputable def L (A B C : P3) : P3 →L[ℝ] P3 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight A +
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight B +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight C)

lemma L_apply (A B C q : P3) : L A B C q = q.1 • A + (q.2.1 • B + q.2.2 • C) := by simp [L]

/-- The coordinates of a point in space, as a map to `Fin 3 → ℝ`. -/
def coords : P3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, (f 1, f 2))
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by simp
  right_inv f := by ext i; fin_cases i <;> simp

lemma det_L (A B C : P3) : (L A B C).det = det3 A B C := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun coords),
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, L, coords, det3, cross]
  ring

/-- The map from the reference tetrahedron to the tetrahedron with corners `P0`, …, `P3`. -/
noncomputable def phi (P0 P1 P2 P3' : P3) (q : P3) : P3 :=
  P0 + L (P1 - P0) (P2 - P0) (P3' - P0) q

/-- Six times the signed volume of the tetrahedron with corners `P0`, …, `P3`. -/
def J (P0 P1 P2 P3' : P3) : ℝ := det3 (P1 - P0) (P2 - P0) (P3' - P0)

/-- The closed tetrahedron with the given corners. -/
noncomputable def tet (P0 P1 P2 P3' : P3) : Set P3 := phi P0 P1 P2 P3' '' K0

/-- The inside of the tetrahedron. -/
noncomputable def tetO (P0 P1 P2 P3' : P3) : Set P3 := phi P0 P1 P2 P3' '' K0o

lemma phi_cont (P0 P1 P2 P3' : P3) : Continuous (phi P0 P1 P2 P3') :=
  continuous_const.add (L _ _ _).continuous

lemma tet_compact (P0 P1 P2 P3' : P3) : IsCompact (tet P0 P1 P2 P3') :=
  K0_compact.image (phi_cont _ _ _ _)

lemma hasFDerivAt_phi (P0 P1 P2 P3' q : P3) :
    HasFDerivAt (phi P0 P1 P2 P3') (L (P1 - P0) (P2 - P0) (P3' - P0)) q :=
  (L _ _ _).hasFDerivAt.const_add P0

lemma L_inj {A B C : P3} (h : det3 A B C ≠ 0) : Function.Injective (L A B C) := by
  intro p q e
  rw [L_apply, L_apply] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun p : P3 => p.2.1) e
  have e3 := congrArg (fun p : P3 => p.2.2) e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3
  have d1 : det3 A B C * (p.1 - q.1) = 0 := by
    simp only [det3, cross]
    linear_combination (B.2.1 * C.2.2 - B.2.2 * C.2.1) * e1 +
      (B.2.2 * C.1 - B.1 * C.2.2) * e2 + (B.1 * C.2.1 - B.2.1 * C.1) * e3
  have d2 : det3 A B C * (p.2.1 - q.2.1) = 0 := by
    simp only [det3, cross]
    linear_combination (C.2.1 * A.2.2 - C.2.2 * A.2.1) * e1 +
      (C.2.2 * A.1 - C.1 * A.2.2) * e2 + (C.1 * A.2.1 - C.2.1 * A.1) * e3
  have d3 : det3 A B C * (p.2.2 - q.2.2) = 0 := by
    simp only [det3, cross]
    linear_combination (A.2.1 * B.2.2 - A.2.2 * B.2.1) * e1 +
      (A.2.2 * B.1 - A.1 * B.2.2) * e2 + (A.1 * B.2.1 - A.2.1 * B.1) * e3
  have c1 := (mul_eq_zero.1 d1).resolve_left h
  have c2 := (mul_eq_zero.1 d2).resolve_left h
  have c3 := (mul_eq_zero.1 d3).resolve_left h
  ext <;> linarith

lemma phi_inj {P0 P1 P2 P3' : P3} (hJ : J P0 P1 P2 P3' ≠ 0) :
    Function.Injective (phi P0 P1 P2 P3') := fun _ _ h => L_inj hJ (add_left_cancel h)

/-- Change of variables: the integral over a tetrahedron, on the reference one. -/
lemma integral_tet {P0 P1 P2 P3' : P3} (hJ : J P0 P1 P2 P3' ≠ 0) (g : P3 → ℝ) :
    ∫ p in tet P0 P1 P2 P3', g p =
      ∫ q in K0, |J P0 P1 P2 P3'| * g (phi P0 P1 P2 P3' q) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume K0_meas
    (fun q _ => (hasFDerivAt_phi P0 P1 P2 P3' q).hasFDerivWithinAt) (phi_inj hJ).injOn g
  rw [det_L] at h
  exact h

/-- A function integrable on the tetrahedron, carried to the reference one. -/
lemma int_pull {P0 P1 P2 P3' : P3} (hJ : J P0 P1 P2 P3' ≠ 0) {g : P3 → ℝ}
    (hg : IntegrableOn g (tet P0 P1 P2 P3')) :
    IntegrableOn (fun q => g (phi P0 P1 P2 P3' q)) K0 := by
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume K0_meas
    (fun q _ => (hasFDerivAt_phi P0 P1 P2 P3' q).hasFDerivWithinAt) (phi_inj hJ).injOn g).1 hg
  rw [det_L] at h
  have h' : IntegrableOn (fun q => |J P0 P1 P2 P3'|⁻¹ *
      (|J P0 P1 P2 P3'| • g (phi P0 P1 P2 P3' q))) K0 := h.const_mul _
  refine h'.congr_fun (fun q _ => ?_) K0_meas
  simp only [smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hJ), one_mul]

/-! ### The faces -/

/-- The point `P + s (Q − P) + t (R − P)` of the face with corners `P`, `Q`, `R`. -/
def fp (P Q R : P3) (v : ℝ × ℝ) : P3 := P + (v.1 • (Q - P) + v.2 • (R - P))

lemma fp_cont (P Q R : P3) : Continuous (fp P Q R) := by unfold fp; fun_prop

/-- The integral of `g` over the reference triangle, at the points of a face. -/
noncomputable def fi (g : P3 → ℝ) (P Q R : P3) : ℝ := ∫ v in T0, g (fp P Q R v)

lemma fi_swap (g : P3 → ℝ) (P Q R : P3) : fi g P R Q = fi g P Q R := by
  rw [fi, fi, ← DivTri.integral_swap (g := fun v => g (fp P Q R v))]
  have e : ∀ v : ℝ × ℝ, fp P R Q v = fp P Q R v.swap := fun v => by
    simp only [fp, Prod.fst_swap, Prod.snd_swap]; rw [add_comm (v.1 • _)]
  simp only [e]

lemma fi_rot (g : P3 → ℝ) (P Q R : P3) : fi g Q R P = fi g P Q R := by
  have hJ : DivTri.J (1, 0) (0, 1) (0, 0) = 1 := by simp [DivTri.J]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume T0_meas
    (fun q _ => (DivTri.hasFDerivAt_phi (1, 0) (0, 1) (0, 0) q).hasFDerivWithinAt)
    (DivTri.phi_inj (by rw [hJ]; exact one_ne_zero)).injOn (fun v => g (fp P Q R v))
  have hd : (((0 : ℝ), (1 : ℝ)).1 - ((1 : ℝ), (0 : ℝ)).1) *
      (((0 : ℝ), (0 : ℝ)).2 - ((1 : ℝ), (0 : ℝ)).2) -
      (((0 : ℝ), (0 : ℝ)).1 - ((1 : ℝ), (0 : ℝ)).1) *
      (((0 : ℝ), (1 : ℝ)).2 - ((1 : ℝ), (0 : ℝ)).2) = 1 := hJ
  rw [DivTri.det_L, hd, abs_one] at h
  have him : DivTri.phi (1, 0) (0, 1) (0, 0) '' T0 = T0 := by
    ext v
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      rw [DivTri.phi_apply]
      exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(v.2, 1 - v.1 - v.2), ⟨h2, by simp only; linarith, by simp only; linarith⟩, ?_⟩
      rw [DivTri.phi_apply]
      ext <;> simp only <;> ring
  rw [him] at h
  rw [fi, fi, h]
  refine setIntegral_congr_fun T0_meas fun v _ => ?_
  have e : fp Q R P v = fp P Q R (DivTri.phi (1, 0) (0, 1) (0, 0) v) := by
    rw [DivTri.phi_apply]
    ext <;> simp [fp] <;> ring
  simp only [e, one_smul]

/-- The part of the field `V` along the vector `N`, at a point. -/
def dot (V : Fin 3 → P3 → ℝ) (N : P3) (p : P3) : ℝ := V 0 p * N.1 + V 1 p * N.2.1 + V 2 p * N.2.2

/-- **The flow of `V` through the face with corners `P`, `Q`, `R`**, towards the side of
`(Q − P) × (R − P)`: twice the area of the face times the average of `V · normal`. -/
noncomputable def face (V : Fin 3 → P3 → ℝ) (P Q R : P3) : ℝ :=
  fi (dot V (cross (Q - P) (R - P))) P Q R

/-- Going around the corners of a face does not change the flow. -/
lemma face_rot (V : Fin 3 → P3 → ℝ) (P Q R : P3) : face V Q R P = face V P Q R := by
  have e : cross (R - Q) (P - Q) = cross (Q - P) (R - P) := by
    ext <;> simp [cross] <;> ring
  rw [face, e, fi_rot, face]

/-- **Exchanging two corners of a face changes the sign of the flow.** -/
lemma face_swap (V : Fin 3 → P3 → ℝ) (P Q R : P3) : face V P R Q = -face V P Q R := by
  rw [face, fi_swap, face, fi, fi, ← integral_neg]
  refine setIntegral_congr_fun T0_meas fun v _ => ?_
  simp only [dot, cross]
  ring

/-! ### The divergence theorem -/

/-- A linear form on space, by its values on the three directions. -/
lemma clm_apply (ℓ : P3 →L[ℝ] ℝ) (A : P3) :
    ℓ A = A.1 * ℓ (E 0) + A.2.1 * ℓ (E 1) + A.2.2 * ℓ (E 2) := by
  have : A = A.1 • E 0 + A.2.1 • E 1 + A.2.2 • E 2 := by ext <;> simp [E]
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]

/-- A change of coordinates that keeps the reference tetrahedron keeps integrals over it. -/
lemma keep {A B C : P3} (hd : |det3 A B C| = 1) (hi : L A B C '' K0 = K0) {g : P3 → ℝ} :
    ∫ q in K0, g (L A B C q) = ∫ q in K0, g q := by
  have h0 : det3 A B C ≠ 0 := fun h => by simp [h] at hd
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume K0_meas
    (fun q _ => (L A B C).hasFDerivAt.hasFDerivWithinAt) (L_inj h0).injOn g
  rw [det_L, hd, hi] at h
  simpa using h.symm

/-- The same change of coordinates keeps integrable functions integrable. -/
lemma keep_int {A B C : P3} (hd : |det3 A B C| = 1) (hi : L A B C '' K0 = K0) {g : P3 → ℝ}
    (hg : IntegrableOn g K0) : IntegrableOn (fun q => g (L A B C q)) K0 := by
  have h0 : det3 A B C ≠ 0 := fun h => by simp [h] at hd
  rw [← hi] at hg
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume K0_meas
    (fun q _ => (L A B C).hasFDerivAt.hasFDerivWithinAt) (L_inj h0).injOn g).1 hg
  rw [det_L, hd] at h
  simpa using h

/-- The `y` part on the reference tetrahedron. -/
lemma part_y {W Wy : P3 → ℝ} (hc : ContinuousOn W K0)
    (hd : ∀ p ∈ K0o, HasDerivAt (fun y => W (p.1, (y, p.2.2))) (Wy p) p.2.1)
    (hi : IntegrableOn Wy K0) :
    ∫ p in K0, Wy p = ∫ v in T0, (W (v.1, (1 - v.1 - v.2, v.2)) - W (v.1, (0, v.2))) := by
  have eL : ∀ q : P3, L (E 1) (E 0) (E 2) q = (q.2.1, (q.1, q.2.2)) := fun q => by
    rw [L_apply]; ext <;> simp [E]
  have d : |det3 (E 1) (E 0) (E 2)| = 1 := by simp [det3, cross, E]
  have im : L (E 1) (E 0) (E 2) '' K0 = K0 := by
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
      rw [eL]; exact ⟨h2, h1, h3, by simp only; linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(p.2.1, (p.1, p.2.2)), ⟨h2, h1, h3, by simp only; linarith⟩, by rw [eL]⟩
  rw [← keep d im]
  have c' : ContinuousOn (fun q => W (L (E 1) (E 0) (E 2) q)) K0 :=
    hc.comp (L _ _ _).continuous.continuousOn fun q hq => by rw [← im]; exact mem_image_of_mem _ hq
  have h := part_x c' (Wx := fun q => Wy (L (E 1) (E 0) (E 2) q))
    (fun q hq => by
      simp only [eL]
      exact hd (q.2.1, (q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2.1, by simp only; linarith [hq.2.2.2]⟩)
    (keep_int d im hi)
  simpa only [eL] using h

/-- The `z` part on the reference tetrahedron. -/
lemma part_z {W Wz : P3 → ℝ} (hc : ContinuousOn W K0)
    (hd : ∀ p ∈ K0o, HasDerivAt (fun z => W (p.1, (p.2.1, z))) (Wz p) p.2.2)
    (hi : IntegrableOn Wz K0) :
    ∫ p in K0, Wz p = ∫ v in T0, (W (v.1, (v.2, 1 - v.1 - v.2)) - W (v.1, (v.2, 0))) := by
  have eL : ∀ q : P3, L (E 2) (E 0) (E 1) q = (q.2.1, (q.2.2, q.1)) := fun q => by
    rw [L_apply]; ext <;> simp [E]
  have d : |det3 (E 2) (E 0) (E 1)| = 1 := by simp [det3, cross, E]
  have im : L (E 2) (E 0) (E 1) '' K0 = K0 := by
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
      rw [eL]; exact ⟨h2, h3, h1, by simp only; linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(p.2.2, (p.1, p.2.1)), ⟨h3, h1, h2, by simp only; linarith⟩, by rw [eL]⟩
  rw [← keep d im]
  have c' : ContinuousOn (fun q => W (L (E 2) (E 0) (E 1) q)) K0 :=
    hc.comp (L _ _ _).continuous.continuousOn fun q hq => by rw [← im]; exact mem_image_of_mem _ hq
  have h := part_x c' (Wx := fun q => Wz (L (E 2) (E 0) (E 1) q))
    (fun q hq => by
      simp only [eL]
      exact hd (q.2.1, (q.2.2, q.1)) ⟨hq.2.1, hq.2.2.1, hq.1, by simp only; linarith [hq.2.2.2]⟩)
    (keep_int d im hi)
  simpa only [eL] using h

/-- A line in the reference tetrahedron, carried to the tetrahedron: its slope. -/
lemma hasDerivAt_phi (P0 P1 P2 P3' : P3) {l : ℝ → P3} {l' : P3} {x : ℝ} (hl : HasDerivAt l l' x) :
    HasDerivAt (fun x => phi P0 P1 P2 P3' (l x)) (L (P1 - P0) (P2 - P0) (P3' - P0) l') x :=
  (hasFDerivAt_phi P0 P1 P2 P3' (l x)).comp_hasDerivAt x hl

lemma fi_int {g : P3 → ℝ} {S : Set P3} (hg : ContinuousOn g S) {P Q R : P3}
    (hS : ∀ v ∈ T0, fp P Q R v ∈ S) : IntegrableOn (fun v => g (fp P Q R v)) T0 :=
  (hg.comp (fp_cont P Q R).continuousOn hS).integrableOn_compact T0_compact

/-- The integral of a sum of three functions. -/
lemma integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, h x ∂μ := by
  have h1 := integral_add hf hg
  have h2 := integral_add (hf.add hg) hh
  simp only [Pi.add_apply] at h2
  rw [h2, h1]

/-- **The divergence theorem on a tetrahedron.** For corners with `J > 0`, a field `V` continuous
on the closed tetrahedron, differentiable inside it with integrable partial derivatives: the
integral of `∂V₀/∂x + ∂V₁/∂y + ∂V₂/∂z` is the flow out through the four faces. The derivatives may
blow up near faces, edges and corners, as long as they stay integrable; `V` must stay continuous
up to them. -/
theorem integral_div_tet {P0 P1 P2 P3' : P3} (hJ : 0 < J P0 P1 P2 P3') {V : Fin 3 → P3 → ℝ}
    {V' : Fin 3 → P3 → P3 →L[ℝ] ℝ} (cV : ∀ i, ContinuousOn (V i) (tet P0 P1 P2 P3'))
    (dV : ∀ i, ∀ p ∈ tetO P0 P1 P2 P3', HasFDerivAt (V i) (V' i p) p)
    (iV : ∀ i j, IntegrableOn (fun p => V' i p (E j)) (tet P0 P1 P2 P3')) :
    ∫ p in tet P0 P1 P2 P3', (V' 0 p (E 0) + V' 1 p (E 1) + V' 2 p (E 2)) =
      face V P1 P2 P3' + face V P0 P3' P2 + face V P0 P1 P3' + face V P0 P2 P1 := by
  set φ := phi P0 P1 P2 P3' with hφ
  set A := P1 - P0 with hA
  set B := P2 - P0 with hB
  set C := P3' - P0 with hC
  have hJ' : J P0 P1 P2 P3' = det3 A B C := rfl
  have hmap : ∀ q ∈ K0, φ q ∈ tet P0 P1 P2 P3' := fun q hq => mem_image_of_mem _ hq
  have hmapO : ∀ q ∈ K0o, φ q ∈ tetO P0 P1 P2 P3' := fun q hq => mem_image_of_mem _ hq
  -- The Piola transform: the parts of `V` along `N`, carried to the reference tetrahedron.
  let W : P3 → P3 → ℝ := fun N q => dot V N (φ q)
  let W' : P3 → P3 → P3 → ℝ := fun N D q =>
    V' 0 (φ q) D * N.1 + V' 1 (φ q) D * N.2.1 + V' 2 (φ q) D * N.2.2
  have cW0 : ∀ N, ContinuousOn (dot V N) (tet P0 P1 P2 P3') := fun N =>
    (((cV 0).mul continuousOn_const).add ((cV 1).mul continuousOn_const)).add
      ((cV 2).mul continuousOn_const)
  have cW : ∀ N, ContinuousOn (W N) K0 := fun N =>
    (cW0 N).comp (phi_cont _ _ _ _).continuousOn hmap
  have dW : ∀ (N l' : P3) (l : ℝ → P3) (x : ℝ), l x ∈ K0o → HasDerivAt l l' x →
      HasDerivAt (fun x => W N (l x)) (W' N (L A B C l') (l x)) x := fun N l' l x hx hl => by
    have h := fun i => (dV i _ (hmapO _ hx)).comp_hasDerivAt x (hasDerivAt_phi P0 P1 P2 P3' hl)
    exact (((h 0).mul_const _).add ((h 1).mul_const _)).add ((h 2).mul_const _)
  have iW : ∀ N D, IntegrableOn (W' N D) K0 := fun N D => by
    have h := fun i => (((int_pull hJ.ne' (iV i 0)).const_mul D.1).add
      ((int_pull hJ.ne' (iV i 1)).const_mul D.2.1)).add ((int_pull hJ.ne' (iV i 2)).const_mul D.2.2)
    refine IntegrableOn.congr_fun ((((h 0).mul_const N.1).add ((h 1).mul_const N.2.1)).add
      ((h 2).mul_const N.2.2)) (fun q _ => ?_) K0_meas
    simp only [W', Pi.add_apply, clm_apply _ D, hφ]
  have LE : L A B C (E 0) = A ∧ L A B C (E 1) = B ∧ L A B C (E 2) = C := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [L_apply] <;> simp [E]
  have hx := part_x (cW (cross B C)) (Wx := W' (cross B C) A) (fun q hq => by
    have := dW (cross B C) (E 0) (fun x => (x, q.2)) q.1 hq
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    rwa [LE.1] at this) (iW _ _)
  have hy := part_y (cW (cross C A)) (Wy := W' (cross C A) B) (fun q hq => by
    have := dW (cross C A) (E 1) (fun y => (q.1, (y, q.2.2))) q.2.1 hq
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
    rwa [LE.2.1] at this) (iW _ _)
  have hz := part_z (cW (cross A B)) (Wz := W' (cross A B) C) (fun q hq => by
    have := dW (cross A B) (E 2) (fun z => (q.1, (q.2.1, z))) q.2.2 hq
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
    rwa [LE.2.2] at this) (iW _ _)
  -- The integral over the tetrahedron is the sum of the three parts.
  have key : ∫ p in tet P0 P1 P2 P3', (V' 0 p (E 0) + V' 1 p (E 1) + V' 2 p (E 2)) =
      (∫ q in K0, W' (cross B C) A q) + (∫ q in K0, W' (cross C A) B q) +
        ∫ q in K0, W' (cross A B) C q := by
    rw [integral_tet hJ.ne', abs_of_pos hJ, ← integral_add3 (iW _ _) (iW _ _) (iW _ _)]
    refine setIntegral_congr_fun K0_meas fun q _ => ?_
    simp only [W', hJ', ← hφ, clm_apply _ A, clm_apply _ B, clm_apply _ C, det3, cross]
    ring
  -- The faces.
  have pφ : ∀ q : P3, φ q = P0 + (q.1 • A + (q.2.1 • B + q.2.2 • C)) := fun q => by
    rw [hφ, phi, L_apply]
  have mem : ∀ (f : ℝ × ℝ → P3) (P Q R : P3), (∀ v, fp P Q R v = φ (f v)) →
      (∀ v ∈ T0, f v ∈ K0) → ∀ v ∈ T0, fp P Q R v ∈ tet P0 P1 P2 P3' :=
    fun f P Q R h1 h2 v hv => by rw [h1]; exact hmap _ (h2 v hv)
  have f1 : ∀ v, fp P1 P2 P3' v = φ (1 - v.1 - v.2, v) := fun v => by
    rw [pφ]; ext <;> simp [fp, hA, hB, hC] <;> ring
  have f2 : ∀ v, fp P2 P1 P3' v = φ (v.1, (1 - v.1 - v.2, v.2)) := fun v => by
    rw [pφ]; ext <;> simp [fp, hA, hB, hC] <;> ring
  have f3 : ∀ v, fp P3' P1 P2 v = φ (v.1, (v.2, 1 - v.1 - v.2)) := fun v => by
    rw [pφ]; ext <;> simp [fp, hA, hB, hC] <;> ring
  have f4 : ∀ v, fp P0 P2 P3' v = φ (0, v) := fun v => by
    rw [pφ]; ext <;> simp [fp, hA, hB, hC]
  have f5 : ∀ v, fp P0 P1 P3' v = φ (v.1, (0, v.2)) := fun v => by
    rw [pφ]; ext <;> simp [fp, hA, hB, hC]
  have f6 : ∀ v, fp P0 P1 P2 v = φ (v.1, (v.2, 0)) := fun v => by
    rw [pφ]; ext <;> simp [fp, hA, hB, hC]
  have m1 := mem _ _ _ _ f1 fun v ⟨h1, h2, h3⟩ =>
    ⟨by simp only; linarith, h1, h2, by simp only; linarith⟩
  have m2 := mem _ _ _ _ f2 fun v ⟨h1, h2, h3⟩ =>
    ⟨h1, by simp only; linarith, h2, by simp only; linarith⟩
  have m3 := mem _ _ _ _ f3 fun v ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, by simp only; linarith, by simp only; linarith⟩
  have m4 := mem _ _ _ _ f4 fun v ⟨h1, h2, h3⟩ => ⟨le_rfl, h1, h2, by simp only; linarith⟩
  have m5 := mem _ _ _ _ f5 fun v ⟨h1, h2, h3⟩ => ⟨h1, le_rfl, h2, by simp only; linarith⟩
  have m6 := mem _ _ _ _ f6 fun v ⟨h1, h2, h3⟩ => ⟨h1, h2, le_rfl, by simp only; linarith⟩
  have ix : ∫ q in K0, W' (cross B C) A q =
      fi (dot V (cross B C)) P1 P2 P3' - fi (dot V (cross B C)) P0 P2 P3' := by
    rw [hx, fi, fi, ← integral_sub (fi_int (cW0 _) m1) (fi_int (cW0 _) m4)]
    simp only [f1, f4, W]
  have iy : ∫ q in K0, W' (cross C A) B q =
      fi (dot V (cross C A)) P1 P2 P3' - fi (dot V (cross C A)) P0 P1 P3' := by
    have s : fi (dot V (cross C A)) P1 P2 P3' = fi (dot V (cross C A)) P2 P1 P3' :=
      (fi_swap _ P1 P2 P3').symm.trans (fi_rot _ P2 P1 P3')
    rw [hy, s, fi, fi, ← integral_sub (fi_int (cW0 _) m2) (fi_int (cW0 _) m5)]
    simp only [f2, f5, W]
  have iz : ∫ q in K0, W' (cross A B) C q =
      fi (dot V (cross A B)) P1 P2 P3' - fi (dot V (cross A B)) P0 P1 P2 := by
    have s : fi (dot V (cross A B)) P1 P2 P3' = fi (dot V (cross A B)) P3' P1 P2 := by
      rw [← fi_rot (P := P3')]
    rw [hz, s, fi, fi, ← integral_sub (fi_int (cW0 _) m3) (fi_int (cW0 _) m6)]
    simp only [f3, f6, W]
  have F1 : face V P1 P2 P3' = fi (dot V (cross B C)) P1 P2 P3' +
      fi (dot V (cross C A)) P1 P2 P3' + fi (dot V (cross A B)) P1 P2 P3' := by
    rw [face, fi, fi, fi, fi, ← integral_add3 (fi_int (cW0 _) m1) (fi_int (cW0 _) m1)
      (fi_int (cW0 _) m1)]
    refine setIntegral_congr_fun T0_meas fun v _ => ?_
    simp only [dot, cross, hA, hB, hC, Prod.fst_sub, Prod.snd_sub]
    ring
  have F2 : face V P0 P3' P2 = -fi (dot V (cross B C)) P0 P2 P3' := by rw [face_swap]; rfl
  have F3 : face V P0 P1 P3' = -fi (dot V (cross C A)) P0 P1 P3' := by
    rw [face_swap V P0 P3' P1, face, fi_swap]
  have F4 : face V P0 P2 P1 = -fi (dot V (cross A B)) P0 P1 P2 := by rw [face_swap]; rfl
  rw [key, ix, iy, iz, F1, F2, F3, F4]
  ring

end DivTet

end Englib
