/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTri.Defs
public import Englib.Core.FiniteElement.Tri

/-!
# A proved bound on the error of plane elasticity on a triangle mesh (constitutive relation error)

The model: a plane body made of triangles, in plane stress or plane strain, with small
displacements and a linear elastic material on each triangle (stress `σ = C ε`, `C` any
symmetric positive definite matrix in Voigt's notation, so isotropic and anisotropic materials
alike). It carries a load `b` per unit of area, a polynomial on each triangle. On each side on
the edge of the region, each part of the displacement (along `x`, along `y`) is either fixed
(`u = g` there, `g` a polynomial) or loaded by a pressure and a shear given as polynomials; a
free side has both loads 0, a roller has one part fixed and the other free.

A solver gives a displacement `u_h`, a polynomial on each triangle, and a *balanced stress*
`σ̂`, also a polynomial on each triangle. The checker verifies, exactly with fractions:
* each triangle has its corners counterclockwise; the compliance `S = C⁻¹` satisfies `S C = I`
  and its three pivots are above 0 (`S`, hence `C`, is positive definite);
* balance: `div σ̂ + b = 0` on each triangle;
* on a side shared by two triangles: they meet corner to corner, `u_h` is the same on both, and
  so is the traction `σ̂ ν`;
* on a side on the edge, part by part: `u_h = g` where fixed, the traction `σ̂ ν` equals the
  load where loaded.

Then, for the true displacement `u`, whatever it is, the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `η² = Σ ∫ (σ̂ − C ε(u_h)) · S (σ̂ − C ε(u_h))`, a
fraction computed exactly (`Sol.energy_le`): the constitutive relation error, the vector form of
the bound of Prager and Synge.

What "the true displacement" means here (`Sol`): each part is continuous on each triangle, has
a derivative inside each triangle with finite integral and finite energy, `u = g` where fixed,
and the model holds in the usual weak sense (`Sol.weak`, the principle of virtual work). The
strains may blow up near corners, as they do at a re-entrant corner or a crack tip.

What is not checked here: that the triangles do not overlap (the checker proves it with
`Englib.Core.FiniteElement.TriCover`, through `Mesh.shape`); that the model fits a real body.
Small displacements, a linear material and a plane state are simplifications: this says nothing
about the strength or the safety of a real part.

## Main definitions

* `ElasTri.Mesh`: the data; `Mesh.ok`: the exact checks; `Mesh.eta2`: the bound.
* `ElasTri.Sol`: a true displacement of the model on the mesh.

## Main statements

* `ElasTri.Sol.energy_le`: **the energy of the error is at most `eta2`**.

## Summary

- Contents: error bounds for plane elasticity on triangle meshes
- Results: **the energy of the error is at most a number the checker computes exactly**,
  whatever the true displacement; its strains may blow up near corners
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap

namespace Englib

open Poly2 DivTri PolyTri

namespace ElasTri

namespace Mesh

variable (M : Mesh)

theorem okPar_eq : M.okPar = M.ok := Par.all_eq _ _

/-- **The bound** `η² = Σ ∫ (σ̂ − C ε(u_h)) · S (σ̂ − C ε(u_h))` over the triangles, computed with
fractions. -/
def eta2 : ℚ := ∑ k ∈ Finset.range M.n, intTri (M.q k) (M.p k 0) (M.p k 1) (M.p k 2)

/-- **The bound as the checker computes it**: `eta2` with each triangle's share rounded up by
`upBits` before the sum (short fractions); at least `eta2` (`eta2_le_eta2Up`). -/
def eta2Up : ℚ :=
  ∑ k ∈ Finset.range M.n, HyperTri.Mesh.upBits (intTri (M.q k) (M.p k 0) (M.p k 1) (M.p k 2))

theorem eta2_le_eta2Up : M.eta2 ≤ M.eta2Up :=
  Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _

theorem eta2Par_eq : M.eta2Par = M.eta2Up := by
  simp only [eta2Par, eta2Up, Par.sum_range, intTriZ_eq]

/-! ### What the checks say, for real numbers -/

/-- Triangle `k`, closed. -/
noncomputable def T (k : ℕ) : Set (ℝ × ℝ) := M.shape.T k

/-- The inside of triangle `k`. -/
noncomputable def TO (k : ℕ) : Set (ℝ × ℝ) := M.shape.TO k

/-- The point at position `t` along side `i` of triangle `k`. -/
noncomputable def seg (k i : ℕ) (t : ℝ) : ℝ × ℝ := M.shape.seg k i t

open HyperTri.Mesh in
/-- The traction of the row `(A, B)` of a stress across the side from `P` to `Q`, at the point
`P + t (Q − P)`: `A ν₁ + B ν₂` with `ν = (Q₂ − P₂, −(Q₁ − P₁))`. -/
lemma ev_flux' (P Q : ℚ × ℚ) (A B : List (List ℚ)) (t : ℝ) :
    Poly.ev (flux P Q A B) t = ev A (pt P + t • (pt Q - pt P)) * ((Q.2 - P.2 : ℚ) : ℝ) -
      ev B (pt P + t • (pt Q - pt P)) * ((Q.1 - P.1 : ℚ) : ℝ) :=
  HyperTri.Mesh.ev_flux P Q A B t

/-- What `ok` says about one side, for real numbers. -/
structure SideFacts (k i : ℕ) : Prop where
  kind_le : M.kind k i ≤ 1
  nbr_lt : M.kind k i = 0 → (M.nbr k i).1 < M.n ∧ (M.nbr k i).2 < 3
  nbr_nbr : M.kind k i = 0 → M.nbr (M.nbr k i).1 (M.nbr k i).2 = (k, i)
  nbr_kind : M.kind k i = 0 → M.kind (M.nbr k i).1 (M.nbr k i).2 = 0
  nbr_P : M.kind k i = 0 → M.p (M.nbr k i).1 (M.nbr k i).2 = M.p k (HyperTri.nx i)
  nbr_Q : M.kind k i = 0 → M.p (M.nbr k i).1 (HyperTri.nx (M.nbr k i).2) = M.p k i
  nbr_ux : M.kind k i = 0 → ∀ t : ℝ,
    ev (M.ux k) (M.seg k i t) = ev (M.ux (M.nbr k i).1) (M.seg k i t)
  nbr_uy : M.kind k i = 0 → ∀ t : ℝ,
    ev (M.uy k) (M.seg k i t) = ev (M.uy (M.nbr k i).1) (M.seg k i t)
  nbr_tx : M.kind k i = 0 → ∀ t : ℝ,
    (ev (M.sxx k) (M.seg k i t) - ev (M.sxx (M.nbr k i).1) (M.seg k i t)) *
        ((M.p k (HyperTri.nx i)).2 - (M.p k i).2 : ℚ) -
      (ev (M.sxy k) (M.seg k i t) - ev (M.sxy (M.nbr k i).1) (M.seg k i t)) *
        ((M.p k (HyperTri.nx i)).1 - (M.p k i).1 : ℚ) = 0
  nbr_ty : M.kind k i = 0 → ∀ t : ℝ,
    (ev (M.sxy k) (M.seg k i t) - ev (M.sxy (M.nbr k i).1) (M.seg k i t)) *
        ((M.p k (HyperTri.nx i)).2 - (M.p k i).2 : ℚ) -
      (ev (M.syy k) (M.seg k i t) - ev (M.syy (M.nbr k i).1) (M.seg k i t)) *
        ((M.p k (HyperTri.nx i)).1 - (M.p k i).1 : ℚ) = 0
  fixx : M.kind k i = 1 → M.fixX k i = true → ∀ t : ℝ,
    ev (M.ux k) (M.seg k i t) = ev M.gx (M.seg k i t)
  fixy : M.kind k i = 1 → M.fixY k i = true → ∀ t : ℝ,
    ev (M.uy k) (M.seg k i t) = ev M.gy (M.seg k i t)
  loadx : M.kind k i = 1 → M.fixX k i = false → ∀ t : ℝ,
    ev (M.sxx k) (M.seg k i t) * ((M.p k (HyperTri.nx i)).2 - (M.p k i).2 : ℚ) -
      ev (M.sxy k) (M.seg k i t) * ((M.p k (HyperTri.nx i)).1 - (M.p k i).1 : ℚ) =
      Poly.ev (M.loadX k i) t
  loady : M.kind k i = 1 → M.fixY k i = false → ∀ t : ℝ,
    ev (M.sxy k) (M.seg k i t) * ((M.p k (HyperTri.nx i)).2 - (M.p k i).2 : ℚ) -
      ev (M.syy k) (M.seg k i t) * ((M.p k (HyperTri.nx i)).1 - (M.p k i).1 : ℚ) =
      Poly.ev (M.loadY k i) t

/-- A polynomial in one variable that `z1` accepts minus another is 0: `a = b` everywhere. -/
lemma ev_z1_sub {q r : List ℚ} (h : HyperTri.Mesh.z1 (Poly.add q (Poly.smul (-1) r)) = true)
    (t : ℝ) : Poly.ev q t = Poly.ev r t := by
  have := HyperTri.Mesh.ev_z1 h t
  rw [Poly.ev_add, Poly.ev_smul] at this
  push_cast at this
  linarith

lemma sideFacts {k i : ℕ} (h : M.sideOk k i = true) : M.SideFacts k i := by
  unfold sideOk at h
  by_cases h0 : M.kind k i = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    refine ⟨by omega, fun _ => ⟨h1, h2⟩, fun _ => h3, fun _ => h4, fun _ => h5, fun _ => h6,
      fun _ t => ?_, fun _ t => ?_, fun _ t => ?_, fun _ t => ?_, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
    · have := HyperTri.Mesh.ev_z1 h7 t
      rw [ev_onSide, HyperTri.Mesh.ev_sub2] at this
      exact sub_eq_zero.1 this
    · have := HyperTri.Mesh.ev_z1 h8 t
      rw [ev_onSide, HyperTri.Mesh.ev_sub2] at this
      exact sub_eq_zero.1 this
    · have := HyperTri.Mesh.ev_z1 h9 t
      rw [ev_flux', HyperTri.Mesh.ev_sub2, HyperTri.Mesh.ev_sub2] at this
      exact this
    · have := HyperTri.Mesh.ev_z1 h10 t
      rw [ev_flux', HyperTri.Mesh.ev_sub2, HyperTri.Mesh.ev_sub2] at this
      exact this
  · by_cases h1 : M.kind k i = 1
    · rw [ite_eq_right h0, ite_eq_left h1] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hx, hy⟩ := h
      refine ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun h => absurd h h0, fun h => absurd h h0, fun _ hf t => ?_, fun _ hf t => ?_,
        fun _ hf t => ?_, fun _ hf t => ?_⟩
      · rw [ite_eq_left hf] at hx
        have := HyperTri.Mesh.ev_z1 hx t
        rw [ev_onSide, HyperTri.Mesh.ev_sub2] at this
        exact sub_eq_zero.1 this
      · rw [ite_eq_left hf] at hy
        have := HyperTri.Mesh.ev_z1 hy t
        rw [ev_onSide, HyperTri.Mesh.ev_sub2] at this
        exact sub_eq_zero.1 this
      · rw [ite_eq_right (by simp [hf])] at hx
        have := ev_z1_sub hx t
        rw [ev_flux'] at this
        exact this
      · rw [ite_eq_right (by simp [hf])] at hy
        have := ev_z1_sub hy t
        rw [ev_flux'] at this
        exact this
    · rw [ite_eq_right h0, ite_eq_right h1] at h
      exact absurd h (by simp)

/-- What `ok` says about one triangle, for real numbers. -/
structure TriFacts (k : ℕ) : Prop where
  J_pos : 0 < J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2))
  inv : ∀ i < 3, ∀ j < 3, M.Sm k i 0 * M.C k 0 j + M.Sm k i 1 * M.C k 1 j +
    M.Sm k i 2 * M.C k 2 j = if i = j then 1 else 0
  d0_pos : 0 < M.d0 k
  d1_pos : 0 < M.d1 k
  d2_pos : 0 < M.d2 k
  balx : ∀ z, ev (dx (M.sxx k)) z + ev (dy (M.sxy k)) z + ev (M.bx k) z = 0
  baly : ∀ z, ev (dx (M.sxy k)) z + ev (dy (M.syy k)) z + ev (M.by_ k) z = 0
  side : ∀ i < 3, M.SideFacts k i

lemma triFacts {k : ℕ} (h : M.triOk k = true) : M.TriFacts k := by
  simp only [triOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hJ, hm⟩, hbx⟩, hby⟩, s0⟩, s1⟩, s2⟩ := h
  simp only [matOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hm
  obtain ⟨⟨⟨hinv, h0⟩, h1⟩, h2⟩ := hm
  refine ⟨?_, fun i hi j hj => ?_, h0, h1, h2, fun z => ?_, fun z => ?_, fun i hi => ?_⟩
  · have e : J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) =
        ((HyperTri.Mesh.Jq (M.p k 0) (M.p k 1) (M.p k 2) : ℚ) : ℝ) := by
      simp only [J, HyperTri.Mesh.Jq, pt]; push_cast; ring
    rw [e]; exact_mod_cast hJ
  · have := hinv i hi j hj
    split_ifs at this ⊢ <;> exact this
  · have := ev_eq_zero_of_isZero _ hbx z
    simpa only [balX, ev_add] using this
  · have := ev_eq_zero_of_isZero _ hby z
    simpa only [balY, ev_add] using this
  · interval_cases i
    · exact M.sideFacts s0
    · exact M.sideFacts s1
    · exact M.sideFacts s2

lemma facts (h : M.ok = true) {k : ℕ} (hk : k < M.n) : M.TriFacts k := by
  simp only [ok, List.all_eq_true, List.mem_range] at h
  exact M.triFacts (h k hk)

/-! ### Tools for the proof -/

lemma T_meas (k : ℕ) : MeasurableSet (M.T k) := M.shape.T_meas k

lemma int_cont {k : ℕ} {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (M.T k)) : IntegrableOn h (M.T k) :=
  M.shape.int_cont hh

lemma int_mul {k : ℕ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (M.T k)) (p : List (List ℚ)) :
    IntegrableOn (fun z => h z * Poly2.ev p z) (M.T k) :=
  M.shape.int_mul hh p

lemma int_poly (k : ℕ) (p : List (List ℚ)) : IntegrableOn (fun z => Poly2.ev p z) (M.T k) :=
  M.int_cont (Poly2.continuous_ev p).continuousOn

/-- Two functions of finite integral and finite energy: their product has a finite integral
(`|f g| ≤ f² + g²`). -/
lemma int_mul2 {k : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IntegrableOn f (M.T k))
    (hg : IntegrableOn g (M.T k)) (hf2 : IntegrableOn (fun z => f z ^ 2) (M.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) :
    IntegrableOn (fun z => f z * g z) (M.T k) := by
  refine Integrable.mono' (hf2.add hg2) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := sq_nonneg (|f z| - |g z|)
  have h2 := sq_abs (f z)
  have h3 := sq_abs (g z)
  simp only [Pi.add_apply]
  nlinarith

/-- A sum of two functions of finite energy has finite energy (`(f + g)² ≤ 2 f² + 2 g²`). -/
lemma int_sq_add {k : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IntegrableOn f (M.T k))
    (hg : IntegrableOn g (M.T k)) (hf2 : IntegrableOn (fun z => f z ^ 2) (M.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) :
    IntegrableOn (fun z => (f z + g z) ^ 2) (M.T k) := by
  have h := (hf2.add hg2).add ((M.int_mul2 hf hg hf2 hg2).const_mul 2)
  refine h.congr_fun (fun z _ => ?_) (M.T_meas k)
  simp only [Pi.add_apply]; ring

end Mesh

/-! ### Algebra: the work of a stress mismatch is at most half the bound plus half the energy -/

/-- A symmetric matrix of three rows with three positive pivots is positive semidefinite:
`w · S w = d₀ (w₀ + …)² + d₁ (w₁ + l₂₁ w₂)² + d₂ w₂² ≥ 0`. -/
lemma quad_nonneg (s00 s01 s02 s11 s12 s22 d0 d1 l21 d2 w0 w1 w2 : ℝ) (h0 : 0 < d0)
    (h1 : 0 < d1) (h2 : 0 < d2) (e0 : d0 = s00) (e1 : d1 = s11 - s01 ^ 2 / d0)
    (el : l21 = (s12 - s01 * s02 / d0) / d1) (e2 : d2 = s22 - s02 ^ 2 / d0 - l21 ^ 2 * d1) :
    0 ≤ s00 * w0 ^ 2 + s11 * w1 ^ 2 + s22 * w2 ^ 2 +
      2 * (s01 * w0 * w1 + s02 * w0 * w2 + s12 * w1 * w2) := by
  have key : s00 * w0 ^ 2 + s11 * w1 ^ 2 + s22 * w2 ^ 2 +
      2 * (s01 * w0 * w1 + s02 * w0 * w2 + s12 * w1 * w2) =
      d0 * (w0 + s01 / d0 * w1 + s02 / d0 * w2) ^ 2 + d1 * (w1 + l21 * w2) ^ 2 + d2 * w2 ^ 2 := by
    have hs00 : s00 = d0 := e0.symm
    have hs11 : s11 = d1 + s01 ^ 2 / d0 := by rw [e1]; ring
    have hs12 : s12 = l21 * d1 + s01 * s02 / d0 := by rw [el]; field_simp; ring
    have hs22 : s22 = d2 + s02 ^ 2 / d0 + l21 ^ 2 * d1 := by rw [e2]; ring
    rw [hs00, hs11, hs12, hs22]
    field_simp
    ring
  rw [key]
  positivity

/-- **The pointwise inequality of the bound.** With `C` the stiffness and `S` a symmetric
positive semidefinite matrix such that `S C = I` (written out entry by entry), a stress mismatch
`τ` and a strain `ε`: `τ · ε ≤ (τ · S τ) / 2 + (ε · C ε) / 2`. -/
lemma work_le (c00 c01 c02 c10 c11 c12 c20 c21 c22 s00 s01 s02 s11 s12 s22 : ℝ)
    (t0 t1 t2 e0 e1 e2 : ℝ)
    (i00 : s00 * c00 + s01 * c10 + s02 * c20 = 1) (i01 : s00 * c01 + s01 * c11 + s02 * c21 = 0)
    (i02 : s00 * c02 + s01 * c12 + s02 * c22 = 0) (i10 : s01 * c00 + s11 * c10 + s12 * c20 = 0)
    (i11 : s01 * c01 + s11 * c11 + s12 * c21 = 1) (i12 : s01 * c02 + s11 * c12 + s12 * c22 = 0)
    (i20 : s02 * c00 + s12 * c10 + s22 * c20 = 0) (i21 : s02 * c01 + s12 * c11 + s22 * c21 = 0)
    (i22 : s02 * c02 + s12 * c12 + s22 * c22 = 1)
    (hS : ∀ w0 w1 w2 : ℝ, 0 ≤ s00 * w0 ^ 2 + s11 * w1 ^ 2 + s22 * w2 ^ 2 +
      2 * (s01 * w0 * w1 + s02 * w0 * w2 + s12 * w1 * w2)) :
    t0 * e0 + t1 * e1 + t2 * e2 ≤
      (s00 * t0 ^ 2 + s11 * t1 ^ 2 + s22 * t2 ^ 2 +
        2 * (s01 * t0 * t1 + s02 * t0 * t2 + s12 * t1 * t2)) / 2 +
      ((c00 * e0 + c01 * e1 + c02 * e2) * e0 + (c10 * e0 + c11 * e1 + c12 * e2) * e1 +
        (c20 * e0 + c21 * e1 + c22 * e2) * e2) / 2 := by
  -- The stress of the strain, `y = C ε`, and the strain recovered from it, `ε = S y`.
  obtain ⟨y0, hy0⟩ : ∃ y, y = c00 * e0 + c01 * e1 + c02 * e2 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y, y = c10 * e0 + c11 * e1 + c12 * e2 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = c20 * e0 + c21 * e1 + c22 * e2 := ⟨_, rfl⟩
  have he0 : e0 = s00 * y0 + s01 * y1 + s02 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-e0) * i00 - e1 * i01 - e2 * i02
  have he1 : e1 = s01 * y0 + s11 * y1 + s12 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-e0) * i10 - e1 * i11 - e2 * i12
  have he2 : e2 = s02 * y0 + s12 * y1 + s22 * y2 := by
    rw [hy0, hy1, hy2]; linear_combination (-e0) * i20 - e1 * i21 - e2 * i22
  have hq := hS (t0 - y0) (t1 - y1) (t2 - y2)
  rw [← hy0, ← hy1, ← hy2]
  have key : (s00 * t0 ^ 2 + s11 * t1 ^ 2 + s22 * t2 ^ 2 +
        2 * (s01 * t0 * t1 + s02 * t0 * t2 + s12 * t1 * t2)) / 2 +
      (y0 * e0 + y1 * e1 + y2 * e2) / 2 - (t0 * e0 + t1 * e1 + t2 * e2) =
      (s00 * (t0 - y0) ^ 2 + s11 * (t1 - y1) ^ 2 + s22 * (t2 - y2) ^ 2 +
        2 * (s01 * (t0 - y0) * (t1 - y1) + s02 * (t0 - y0) * (t2 - y2) +
          s12 * (t1 - y1) * (t2 - y2))) / 2 := by
    linear_combination (y0 / 2 - t0) * he0 + (y1 / 2 - t1) * he1 + (y2 / 2 - t2) * he2
  linarith

/-! ### The true displacement -/

/-- The strain (Voigt's notation) of a displacement whose parts have the derivatives `a` (part
along `x`) and `b` (part along `y`), part `i`: `∂u_x/∂x`, `∂u_y/∂y`, `∂u_x/∂y + ∂u_y/∂x`. -/
noncomputable def strain (a b : ℝ × ℝ →L[ℝ] ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a (1, 0) else if i = 1 then b (0, 1) else a (0, 1) + b (1, 0)

/-- The work `η · C ε` of the stress `C ε` of the strain `ε` on the strain `η`. -/
noncomputable def work (C : ℕ → ℕ → ℚ) (ε η : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, (C i j : ℝ) * ε j * η i

namespace Mesh

variable (M : Mesh)

/-- The work of the loads on the edge along side `i` of triangle `k`, for a displacement with
parts `w1`, `w2`: on a side on the edge, the integral over the side of the traction times the
displacement, for each part that is not fixed (the traction times `|PQ|`, `loadX` and `loadY`,
against the side parameter `t`); 0 on a shared side. -/
noncomputable def bd (k i : ℕ) (w1 w2 : ℝ × ℝ → ℝ) : ℝ :=
  if M.kind k i = 1 then
    (if M.fixX k i then 0 else ∫ t in (0 : ℝ)..1, Poly.ev (M.loadX k i) t * w1 (M.seg k i t)) +
      (if M.fixY k i then 0 else ∫ t in (0 : ℝ)..1, Poly.ev (M.loadY k i) t * w2 (M.seg k i t))
  else 0

/-- The flow out through side `i` of triangle `k` of the field `(A w, B w)`. -/
noncomputable def sd (A B : List (List ℚ)) (w : ℝ × ℝ → ℝ) (k i : ℕ) : ℝ :=
  side (fun z => Poly2.ev A z * w z) (fun z => Poly2.ev B z * w z) (pt (M.p k i))
    (pt (M.p k (HyperTri.nx i)))

/-- A product of a polynomial and an integrable function plus a continuous function times a
polynomial is integrable. -/
lemma int_lin2 {k : ℕ} {g w : ℝ × ℝ → ℝ} (hg : IntegrableOn g (M.T k))
    (hw : ContinuousOn w (M.T k)) (A r : List (List ℚ)) :
    IntegrableOn (fun z => Poly2.ev A z * g z + w z * Poly2.ev r z) (M.T k) := by
  have h := (M.int_mul hg A).add (M.int_cont (hw.mul (Poly2.continuous_ev r).continuousOn))
  refine h.congr_fun (fun z _ => ?_) (M.T_meas k)
  simp only [Pi.add_apply, Pi.mul_apply]; ring

/-- **The divergence theorem for one row `(A, B)` of the stress times a displacement `w`** on
triangle `k`: `∫ (div (A, B) w + (A, B) · ∇w)` is the flow of `(A w, B w)` out through the three
sides. `w` is continuous on the closed triangle; its derivative may blow up near the sides, as
long as it stays integrable. -/
lemma div_row {k : ℕ} (hJ : 0 < J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)))
    (A B : List (List ℚ)) {w : ℝ × ℝ → ℝ} {w' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hc : ContinuousOn w (M.T k)) (hd : ∀ z ∈ M.TO k, HasFDerivAt w (w' z) z)
    (hx : IntegrableOn (fun z => w' z (1, 0)) (M.T k))
    (hy : IntegrableOn (fun z => w' z (0, 1)) (M.T k)) :
    ∫ z in M.T k, ((Poly2.ev (dx A) z + Poly2.ev (dy B) z) * w z +
        (Poly2.ev A z * w' z (1, 0) + Poly2.ev B z * w' z (0, 1))) =
      M.sd A B w k 0 + M.sd A B w k 1 + M.sd A B w k 2 := by
  set F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    Poly2.ev A z • w' z + w z • HyperTri.Mesh.dP A z
  set G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z =>
    Poly2.ev B z • w' z + w z • HyperTri.Mesh.dP B z
  have v1 : ∀ z, F' z (1, 0) = Poly2.ev A z * w' z (1, 0) + w z * Poly2.ev (dx A) z := by
    intro z; simp only [F', add_apply, smul_apply,
      HyperTri.Mesh.dP_10, smul_eq_mul]
  have v2 : ∀ z, F' z (0, 1) = Poly2.ev A z * w' z (0, 1) + w z * Poly2.ev (dy A) z := by
    intro z; simp only [F', add_apply, smul_apply,
      HyperTri.Mesh.dP_01, smul_eq_mul]
  have v3 : ∀ z, G' z (1, 0) = Poly2.ev B z * w' z (1, 0) + w z * Poly2.ev (dx B) z := by
    intro z; simp only [G', add_apply, smul_apply,
      HyperTri.Mesh.dP_10, smul_eq_mul]
  have v4 : ∀ z, G' z (0, 1) = Poly2.ev B z * w' z (0, 1) + w z * Poly2.ev (dy B) z := by
    intro z; simp only [G', add_apply, smul_apply,
      HyperTri.Mesh.dP_01, smul_eq_mul]
  have h := integral_div_tri hJ
    (F := fun z => Poly2.ev A z * w z) (G := fun z => Poly2.ev B z * w z)
    (F' := F') (G' := G')
    ((Poly2.continuous_ev _).continuousOn.mul hc) ((Poly2.continuous_ev _).continuousOn.mul hc)
    (fun z hz => (hasFDerivAt_ev A z).mul (hd z hz))
    (fun z hz => (hasFDerivAt_ev B z).mul (hd z hz))
    (by rw [show (fun z => F' z (1, 0)) = _ from funext v1]; exact M.int_lin2 hx hc _ _)
    (by rw [show (fun z => F' z (0, 1)) = _ from funext v2]; exact M.int_lin2 hy hc _ _)
    (by rw [show (fun z => G' z (1, 0)) = _ from funext v3]; exact M.int_lin2 hx hc _ _)
    (by rw [show (fun z => G' z (0, 1)) = _ from funext v4]; exact M.int_lin2 hy hc _ _)
  have e1 : ∫ z in M.T k, ((Poly2.ev (dx A) z + Poly2.ev (dy B) z) * w z +
        (Poly2.ev A z * w' z (1, 0) + Poly2.ev B z * w' z (0, 1))) =
      ∫ z in M.T k, (F' z (1, 0) + G' z (0, 1)) := by
    refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
    rw [v1, v4]; ring
  rw [e1]
  exact h

end Mesh

/-- Test displacements for the weak form: two parts `v1`, `v2`, one function of each per
triangle, continuous on the closed triangle, with derivatives `v1'`, `v2'` inside whose parts
have finite integral and finite energy, the same values on both sides of a shared side, and `0`
where the displacement is fixed. -/
structure Adm (M : Mesh) (v1 v2 : ℕ → ℝ × ℝ → ℝ)
    (v1' v2' : ℕ → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) : Prop where
  cont1 : ∀ k < M.n, ContinuousOn (v1 k) (M.T k)
  cont2 : ∀ k < M.n, ContinuousOn (v2 k) (M.T k)
  diff1 : ∀ k < M.n, ∀ z ∈ M.TO k, HasFDerivAt (v1 k) (v1' k z) z
  diff2 : ∀ k < M.n, ∀ z ∈ M.TO k, HasFDerivAt (v2 k) (v2' k z) z
  ix1 : ∀ k < M.n, IntegrableOn (fun z => v1' k z (1, 0)) (M.T k)
  iy1 : ∀ k < M.n, IntegrableOn (fun z => v1' k z (0, 1)) (M.T k)
  ix2 : ∀ k < M.n, IntegrableOn (fun z => v2' k z (1, 0)) (M.T k)
  iy2 : ∀ k < M.n, IntegrableOn (fun z => v2' k z (0, 1)) (M.T k)
  sx1 : ∀ k < M.n, IntegrableOn (fun z => v1' k z (1, 0) ^ 2) (M.T k)
  sy1 : ∀ k < M.n, IntegrableOn (fun z => v1' k z (0, 1) ^ 2) (M.T k)
  sx2 : ∀ k < M.n, IntegrableOn (fun z => v2' k z (1, 0) ^ 2) (M.T k)
  sy2 : ∀ k < M.n, IntegrableOn (fun z => v2' k z (0, 1) ^ 2) (M.T k)
  shared1 : ∀ k < M.n, ∀ i < 3, M.kind k i = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
    v1 k (M.seg k i t) = v1 (M.nbr k i).1 (M.seg k i t)
  shared2 : ∀ k < M.n, ∀ i < 3, M.kind k i = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
    v2 k (M.seg k i t) = v2 (M.nbr k i).1 (M.seg k i t)
  fixed1 : ∀ k < M.n, ∀ i < 3, M.kind k i = 1 → M.fixX k i = true → ∀ t ∈ Icc (0 : ℝ) 1,
    v1 k (M.seg k i t) = 0
  fixed2 : ∀ k < M.n, ∀ i < 3, M.kind k i = 1 → M.fixY k i = true → ∀ t ∈ Icc (0 : ℝ) 1,
    v2 k (M.seg k i t) = 0

/-- A true displacement of the model on the mesh: parts `u1` (along `x`) and `u2` (along `y`),
with derivatives `u1'`, `u2'`.
* each part is continuous on each closed triangle and has a derivative inside each triangle (it
  may have a kink where two triangles meet, and its strains may blow up near corners and sides);
* the derivatives have finite integral and finite energy on each triangle;
* `u = g` where the displacement is fixed;
* `weak`: the model holds in the weak sense (the principle of virtual work): for every test
  displacement `v`, `Σ ∫ ε(v) · C ε(u) = Σ ∫ b · v + (the work of the loads on the edge)`. -/
structure Sol (M : Mesh) where
  /-- The true displacement, part along `x`. -/
  u1 : ℝ × ℝ → ℝ
  /-- The true displacement, part along `y`. -/
  u2 : ℝ × ℝ → ℝ
  /-- The derivative of `u1`, inside the triangles. -/
  u1' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ
  /-- The derivative of `u2`, inside the triangles. -/
  u2' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ
  cont1 : ∀ k < M.n, ContinuousOn u1 (M.T k)
  cont2 : ∀ k < M.n, ContinuousOn u2 (M.T k)
  diff1 : ∀ k < M.n, ∀ z ∈ M.TO k, HasFDerivAt u1 (u1' z) z
  diff2 : ∀ k < M.n, ∀ z ∈ M.TO k, HasFDerivAt u2 (u2' z) z
  ix1 : ∀ k < M.n, IntegrableOn (fun z => u1' z (1, 0)) (M.T k)
  iy1 : ∀ k < M.n, IntegrableOn (fun z => u1' z (0, 1)) (M.T k)
  ix2 : ∀ k < M.n, IntegrableOn (fun z => u2' z (1, 0)) (M.T k)
  iy2 : ∀ k < M.n, IntegrableOn (fun z => u2' z (0, 1)) (M.T k)
  sx1 : ∀ k < M.n, IntegrableOn (fun z => u1' z (1, 0) ^ 2) (M.T k)
  sy1 : ∀ k < M.n, IntegrableOn (fun z => u1' z (0, 1) ^ 2) (M.T k)
  sx2 : ∀ k < M.n, IntegrableOn (fun z => u2' z (1, 0) ^ 2) (M.T k)
  sy2 : ∀ k < M.n, IntegrableOn (fun z => u2' z (0, 1) ^ 2) (M.T k)
  fixed1 : ∀ k < M.n, ∀ i < 3, M.kind k i = 1 → M.fixX k i = true → ∀ t ∈ Icc (0 : ℝ) 1,
    u1 (M.seg k i t) = Poly2.ev M.gx (M.seg k i t)
  fixed2 : ∀ k < M.n, ∀ i < 3, M.kind k i = 1 → M.fixY k i = true → ∀ t ∈ Icc (0 : ℝ) 1,
    u2 (M.seg k i t) = Poly2.ev M.gy (M.seg k i t)
  weak : ∀ v1 v2 v1' v2', Adm M v1 v2 v1' v2' →
    ∑ k ∈ Finset.range M.n, ∫ z in M.T k, work (M.C k) (strain (u1' z) (u2' z))
        (strain (v1' k z) (v2' k z)) =
      (∑ k ∈ Finset.range M.n, ∫ z in M.T k,
          (Poly2.ev (M.bx k) z * v1 k z + Poly2.ev (M.by_ k) z * v2 k z)) +
        ∑ k ∈ Finset.range M.n, ∑ i ∈ Finset.range 3, M.bd k i (v1 k) (v2 k)

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- The error `u − u_h` on triangle `k`, part along `x`. -/
noncomputable def e1 (k : ℕ) (z : ℝ × ℝ) : ℝ := S.u1 z - Poly2.ev (M.ux k) z

/-- The error `u − u_h` on triangle `k`, part along `y`. -/
noncomputable def e2 (k : ℕ) (z : ℝ × ℝ) : ℝ := S.u2 z - Poly2.ev (M.uy k) z

/-- The derivative of the error, part along `x`. -/
noncomputable def d1 (k : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  S.u1' z - HyperTri.Mesh.dP (M.ux k) z

/-- The derivative of the error, part along `y`. -/
noncomputable def d2 (k : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  S.u2' z - HyperTri.Mesh.dP (M.uy k) z

/-- The strain of the error on triangle `k`. -/
noncomputable def ε (k : ℕ) (z : ℝ × ℝ) : ℕ → ℝ := strain (S.d1 k z) (S.d2 k z)

/-- **The energy of the error**: `Σ ∫ ε(u − u_h) · C ε(u − u_h)` over the triangles. -/
noncomputable def energy : ℝ :=
  ∑ k ∈ Finset.range M.n, ∫ z in M.T k, work (M.C k) (S.ε k z) (S.ε k z)

lemma d1_10 (k : ℕ) (z : ℝ × ℝ) : S.d1 k z (1, 0) = S.u1' z (1, 0) - Poly2.ev (dx (M.ux k)) z := by
  simp [d1, HyperTri.Mesh.dP_10]

lemma d1_01 (k : ℕ) (z : ℝ × ℝ) : S.d1 k z (0, 1) = S.u1' z (0, 1) - Poly2.ev (dy (M.ux k)) z := by
  simp [d1, HyperTri.Mesh.dP_01]

lemma d2_10 (k : ℕ) (z : ℝ × ℝ) : S.d2 k z (1, 0) = S.u2' z (1, 0) - Poly2.ev (dx (M.uy k)) z := by
  simp [d2, HyperTri.Mesh.dP_10]

lemma d2_01 (k : ℕ) (z : ℝ × ℝ) : S.d2 k z (0, 1) = S.u2' z (0, 1) - Poly2.ev (dy (M.uy k)) z := by
  simp [d2, HyperTri.Mesh.dP_01]

lemma e1_cont {k : ℕ} (hk : k < M.n) : ContinuousOn (S.e1 k) (M.T k) :=
  (S.cont1 k hk).sub (Poly2.continuous_ev _).continuousOn

lemma e2_cont {k : ℕ} (hk : k < M.n) : ContinuousOn (S.e2 k) (M.T k) :=
  (S.cont2 k hk).sub (Poly2.continuous_ev _).continuousOn

/-- A part of the derivative minus a polynomial: finite integral. -/
lemma int_sub {k : ℕ} {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (M.T k)) (p : List (List ℚ)) :
    IntegrableOn (fun z => g z - Poly2.ev p z) (M.T k) :=
  hg.sub (M.int_poly k p)

/-- A part of the derivative minus a polynomial: finite energy. -/
lemma sq_sub {k : ℕ} {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (M.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) (p : List (List ℚ)) :
    IntegrableOn (fun z => (g z - Poly2.ev p z) ^ 2) (M.T k) :=
  HyperTri.Pre.int_sq (M := M.shape) p hg hg2

/-- The four partial derivatives of the error: finite integral and finite energy. -/
lemma parts {k : ℕ} (hk : k < M.n) :
    (IntegrableOn (fun z => S.d1 k z (1, 0)) (M.T k) ∧
      IntegrableOn (fun z => S.d1 k z (1, 0) ^ 2) (M.T k)) ∧
    (IntegrableOn (fun z => S.d1 k z (0, 1)) (M.T k) ∧
      IntegrableOn (fun z => S.d1 k z (0, 1) ^ 2) (M.T k)) ∧
    (IntegrableOn (fun z => S.d2 k z (1, 0)) (M.T k) ∧
      IntegrableOn (fun z => S.d2 k z (1, 0) ^ 2) (M.T k)) ∧
    (IntegrableOn (fun z => S.d2 k z (0, 1)) (M.T k) ∧
      IntegrableOn (fun z => S.d2 k z (0, 1) ^ 2) (M.T k)) := by
  simp only [d1_10, d1_01, d2_10, d2_01]
  exact ⟨⟨int_sub (S.ix1 k hk) _, sq_sub (S.ix1 k hk) (S.sx1 k hk) _⟩,
    ⟨int_sub (S.iy1 k hk) _, sq_sub (S.iy1 k hk) (S.sy1 k hk) _⟩,
    ⟨int_sub (S.ix2 k hk) _, sq_sub (S.ix2 k hk) (S.sx2 k hk) _⟩,
    ⟨int_sub (S.iy2 k hk) _, sq_sub (S.iy2 k hk) (S.sy2 k hk) _⟩⟩

/-- Each part of the strain of the error: finite integral and finite energy. -/
lemma ε_int {k : ℕ} (hk : k < M.n) (i : ℕ) :
    IntegrableOn (fun z => S.ε k z i) (M.T k) ∧
      IntegrableOn (fun z => S.ε k z i ^ 2) (M.T k) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := S.parts hk
  by_cases h0 : i = 0
  · subst h0; simpa [ε, strain] using And.intro a1 a2
  by_cases h1 : i = 1
  · subst h1; simpa [ε, strain] using And.intro d1 d2
  simp only [ε, strain, h0, h1, ↓reduceIte]
  exact ⟨b1.add c1, M.int_sq_add b1 c1 b2 c2⟩

/-- The energy density of the error has a finite integral on each triangle. -/
lemma int_work {k : ℕ} (hk : k < M.n) :
    IntegrableOn (fun z => work (M.C k) (S.ε k z) (S.ε k z)) (M.T k) := by
  unfold work
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := (M.int_mul2 (S.ε_int hk j).1 (S.ε_int hk i).1 (S.ε_int hk j).2
    (S.ε_int hk i).2).const_mul (M.C k i j : ℝ)
  simpa only [mul_assoc] using h

/-- The flow of the traction of the balanced stress times the error out through side `i`. -/
noncomputable def Sd (k i : ℕ) : ℝ :=
  M.sd (M.sxx k) (M.sxy k) (S.e1 k) k i + M.sd (M.sxy k) (M.syy k) (S.e2 k) k i

end Sol

namespace Mesh

variable (M : Mesh)

/-- The point along a side, written out. -/
lemma seg_eq (k i : ℕ) (t : ℝ) :
    M.seg k i t = pt (M.p k i) + t • (pt (M.p k (HyperTri.nx i)) - pt (M.p k i)) := rfl

/-- On a shared side, the flows of a row of the stress times the displacement out of the two
triangles cancel, when the displacements agree on the side and so do the tractions. -/
lemma sd_pair {k i : ℕ} (F : M.SideFacts k i) (h0 : M.kind k i = 0)
    (A B A' B' : List (List ℚ)) (w w' : ℝ × ℝ → ℝ)
    (hw : ∀ t : ℝ, w (M.seg k i t) = w' (M.seg k i t))
    (hf : ∀ t : ℝ, (ev A (M.seg k i t) - ev A' (M.seg k i t)) *
        ((M.p k (HyperTri.nx i)).2 - (M.p k i).2 : ℚ) -
      (ev B (M.seg k i t) - ev B' (M.seg k i t)) *
        ((M.p k (HyperTri.nx i)).1 - (M.p k i).1 : ℚ) = 0) :
    M.sd A B w k i + M.sd A' B' w' (M.nbr k i).1 (M.nbr k i).2 = 0 := by
  have e2 : M.sd A' B' w' (M.nbr k i).1 (M.nbr k i).2 =
      -side (fun z => Poly2.ev A' z * w' z) (fun z => Poly2.ev B' z * w' z)
        (pt (M.p k i)) (pt (M.p k (HyperTri.nx i))) := by
    rw [sd, F.nbr_P h0, F.nbr_Q h0, HyperTri.Mesh.side_rev]
  have e1 : M.sd A B w k i =
      side (fun z => Poly2.ev A' z * w' z) (fun z => Poly2.ev B' z * w' z)
        (pt (M.p k i)) (pt (M.p k (HyperTri.nx i))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hu := hw t
    have hq := hf t
    simp only [seg_eq] at hu hq
    set z := pt (M.p k i) + t • (pt (M.p k (HyperTri.nx i)) - pt (M.p k i))
    simp only [hu]
    simp only [pt] at hq ⊢
    push_cast at hq
    linear_combination (w' z) * hq
  rw [e1, e2]; ring

/-- A row of the stress times a displacement that is 0 on the side: no flow. -/
lemma sd_zero {k i : ℕ} (A B : List (List ℚ)) (w : ℝ × ℝ → ℝ)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w (M.seg k i t) = 0) : M.sd A B w k i = 0 := by
  rw [sd, side]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans (by simp)
  rw [uIcc_of_le zero_le_one] at ht
  have h3 := hw t ht
  simp only [seg_eq] at h3
  simp only [h3, mul_zero, zero_mul, sub_zero]

/-- A row of the stress whose traction on the side is the load `L`: the flow is the work of
the load on the displacement. -/
lemma sd_load {k i : ℕ} (A B : List (List ℚ)) (w : ℝ × ℝ → ℝ) (L : List ℚ)
    (hl : ∀ t : ℝ, ev A (M.seg k i t) * ((M.p k (HyperTri.nx i)).2 - (M.p k i).2 : ℚ) -
      ev B (M.seg k i t) * ((M.p k (HyperTri.nx i)).1 - (M.p k i).1 : ℚ) = Poly.ev L t) :
    M.sd A B w k i = ∫ t in (0 : ℝ)..1, Poly.ev L t * w (M.seg k i t) := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hq := hl t
  simp only [seg_eq] at hq ⊢
  set z := pt (M.p k i) + t • (pt (M.p k (HyperTri.nx i)) - pt (M.p k i))
  simp only [pt] at hq ⊢
  push_cast at hq
  linear_combination (w z) * hq

end Mesh

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- On a shared side, the flows of the traction times the error out of the two triangles
cancel. -/
lemma Sd_pair (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 3) (h0 : M.kind k i = 0) :
    S.Sd k i + S.Sd (M.nbr k i).1 (M.nbr k i).2 = 0 := by
  have F := (M.facts h hk).side i hi
  have hx := M.sd_pair F h0 (M.sxx k) (M.sxy k) (M.sxx (M.nbr k i).1) (M.sxy (M.nbr k i).1)
    (S.e1 k) (S.e1 (M.nbr k i).1) (fun t => by simp only [e1, F.nbr_ux h0 t]) (F.nbr_tx h0)
  have hy := M.sd_pair F h0 (M.sxy k) (M.syy k) (M.sxy (M.nbr k i).1) (M.syy (M.nbr k i).1)
    (S.e2 k) (S.e2 (M.nbr k i).1) (fun t => by simp only [e2, F.nbr_uy h0 t]) (F.nbr_ty h0)
  simp only [Sd]
  linarith

/-- On a side on the edge, the flow of the traction times the error is the work of the loads
on the error (0 where the displacement is fixed, where the error is 0). -/
lemma Sd_edge (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 3) (h1 : M.kind k i = 1) :
    S.Sd k i = M.bd k i (S.e1 k) (S.e2 k) := by
  have F := (M.facts h hk).side i hi
  rw [Sd, Mesh.bd, ite_eq_left h1]
  congr 1
  · cases hf : M.fixX k i
    · rw [ite_eq_right (by simp)]
      exact M.sd_load _ _ _ _ (F.loadx h1 hf)
    · rw [ite_eq_left rfl]
      refine M.sd_zero _ _ _ fun t ht => ?_
      rw [e1, S.fixed1 k hk i hi h1 hf t ht, F.fixx h1 hf t, sub_self]
  · cases hf : M.fixY k i
    · rw [ite_eq_right (by simp)]
      exact M.sd_load _ _ _ _ (F.loady h1 hf)
    · rw [ite_eq_left rfl]
      refine M.sd_zero _ _ _ fun t ht => ?_
      rw [e2, S.fixed2 k hk i hi h1 hf t ht, F.fixy h1 hf t, sub_self]

/-- **The flows of the traction times the error through all the sides add up to the work of
the loads on the edge on the error.** -/
lemma sides_eq (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, (S.Sd k 0 + S.Sd k 1 + S.Sd k 2) =
      ∑ k ∈ Finset.range M.n, ∑ i ∈ Finset.range 3, M.bd k i (S.e1 k) (S.e2 k) := by
  set G : ℕ × ℕ → ℝ := fun x => S.Sd x.1 x.2 - M.bd x.1 x.2 (S.e1 x.1) (S.e2 x.1)
  have e : ∑ k ∈ Finset.range M.n, (S.Sd k 0 + S.Sd k 1 + S.Sd k 2) -
      ∑ k ∈ Finset.range M.n, ∑ i ∈ Finset.range 3, M.bd k i (S.e1 k) (S.e2 k) =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 3, G x := by
    rw [Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [G, Finset.sum_range_succ]
  have mem : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 3, x.1 < M.n ∧ x.2 < 3 := by
    intro x hx; simpa using hx
  have bd0 : ∀ k i, M.kind k i = 0 → M.bd k i (S.e1 k) (S.e2 k) = 0 := by
    intro k i h0; rw [Mesh.bd, ite_eq_right (by omega)]
  have g1 : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 3,
      G x + G (if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x) = 0 := by
    intro x hx
    obtain ⟨hk, hi⟩ := mem x hx
    have F := (M.facts h hk).side x.2 hi
    by_cases h0 : M.kind x.1 x.2 = 0
    · rw [ite_eq_left h0]
      simp only [G, bd0 _ _ h0, bd0 _ _ (F.nbr_kind h0)]
      linarith [S.Sd_pair h hk hi h0]
    · have h1 : M.kind x.1 x.2 = 1 := by have := F.kind_le; omega
      rw [ite_eq_right h0]
      simp only [G, S.Sd_edge h hk hi h1, sub_self, add_zero]
  have hz : ∑ x ∈ Finset.range M.n ×ˢ Finset.range 3, G x = 0 := by
    refine Finset.sum_involution (fun x _ => if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x)
      g1 (fun x hx hne heq => hne ?_) (fun x hx => ?_) (fun x hx => ?_)
    · have := g1 x hx
      rw [heq] at this
      linarith
    · obtain ⟨hk, hi⟩ := mem x hx
      by_cases h0 : M.kind x.1 x.2 = 0
      · have F := (M.facts h hk).side x.2 hi
        rw [ite_eq_left h0]
        simpa using F.nbr_lt h0
      · rw [ite_eq_right h0]; exact hx
    · obtain ⟨hk, hi⟩ := mem x hx
      by_cases h0 : M.kind x.1 x.2 = 0
      · have F := (M.facts h hk).side x.2 hi
        simp only [ite_eq_left h0, F.nbr_kind h0, F.nbr_nbr h0, ite_true]
      · simp only [ite_eq_right h0]
  linarith [e, hz]

/-- The weak form, used with the error `u − u_h` as the test displacement. -/
lemma weak_e (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, ∫ z in M.T k, work (M.C k) (strain (S.u1' z) (S.u2' z)) (S.ε k z) =
      (∑ k ∈ Finset.range M.n, ∫ z in M.T k,
          (Poly2.ev (M.bx k) z * S.e1 k z + Poly2.ev (M.by_ k) z * S.e2 k z)) +
        ∑ k ∈ Finset.range M.n, ∑ i ∈ Finset.range 3, M.bd k i (S.e1 k) (S.e2 k) := by
  have adm : Adm M (fun k => S.e1 k) (fun k => S.e2 k) (fun k => S.d1 k) (fun k => S.d2 k) := by
    refine ⟨fun k hk => S.e1_cont hk, fun k hk => S.e2_cont hk,
      fun k hk z hz => (S.diff1 k hk z hz).sub (hasFDerivAt_ev (M.ux k) z),
      fun k hk z hz => (S.diff2 k hk z hz).sub (hasFDerivAt_ev (M.uy k) z),
      fun k hk => (S.parts hk).1.1, fun k hk => (S.parts hk).2.1.1,
      fun k hk => (S.parts hk).2.2.1.1, fun k hk => (S.parts hk).2.2.2.1,
      fun k hk => (S.parts hk).1.2, fun k hk => (S.parts hk).2.1.2,
      fun k hk => (S.parts hk).2.2.1.2, fun k hk => (S.parts hk).2.2.2.2, ?_, ?_, ?_, ?_⟩
    · intro k hk i hi h0 t _
      simp only [e1, ((M.facts h hk).side i hi).nbr_ux h0 t]
    · intro k hk i hi h0 t _
      simp only [e2, ((M.facts h hk).side i hi).nbr_uy h0 t]
    · intro k hk i hi h1 hf t ht
      simp only [e1, S.fixed1 k hk i hi h1 hf t ht, ((M.facts h hk).side i hi).fixx h1 hf t,
        sub_self]
    · intro k hk i hi h1 hf t ht
      simp only [e2, S.fixed2 k hk i hi h1 hf t ht, ((M.facts h hk).side i hi).fixy h1 hf t,
        sub_self]
  exact S.weak _ _ _ _ adm

end Sol

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- The compliance is symmetric. -/
lemma Sm_symm (k : ℕ) : M.Sm k 1 0 = M.Sm k 0 1 ∧ M.Sm k 2 0 = M.Sm k 0 2 ∧
    M.Sm k 2 1 = M.Sm k 1 2 := by
  simp [Mesh.Sm]

/-- **The pointwise inequality on triangle `k`**: the work of the stress mismatch on the strain
of the error is at most half the density of the bound plus half the energy density. -/
lemma tau_le (h : M.ok = true) {k : ℕ} (hk : k < M.n) (z : ℝ × ℝ) :
    S.ε k z 0 * Poly2.ev (M.tau k 0) z + S.ε k z 1 * Poly2.ev (M.tau k 1) z +
        S.ε k z 2 * Poly2.ev (M.tau k 2) z ≤
      Poly2.ev (M.q k) z / 2 + work (M.C k) (S.ε k z) (S.ε k z) / 2 := by
  have F := M.facts h hk
  obtain ⟨s10, s20, s21⟩ := Sm_symm (M := M) k
  have inv : ∀ i < 3, ∀ j < 3, ((M.Sm k i 0 : ℚ) : ℝ) * (M.C k 0 j : ℝ) +
      (M.Sm k i 1 : ℝ) * (M.C k 1 j : ℝ) + (M.Sm k i 2 : ℝ) * (M.C k 2 j : ℝ) =
      if i = j then 1 else 0 := by
    intro i hi j hj
    have := F.inv i hi j hj
    split_ifs at this ⊢ <;> exact_mod_cast this
  have i00 := inv 0 (by norm_num) 0 (by norm_num)
  rw [ite_eq_left rfl] at i00
  have i01 := inv 0 (by norm_num) 1 (by norm_num)
  rw [ite_eq_right (by norm_num)] at i01
  have i02 := inv 0 (by norm_num) 2 (by norm_num)
  rw [ite_eq_right (by norm_num)] at i02
  have i10 := inv 1 (by norm_num) 0 (by norm_num)
  rw [s10, ite_eq_right (by norm_num)] at i10
  have i11 := inv 1 (by norm_num) 1 (by norm_num)
  rw [s10, ite_eq_left rfl] at i11
  have i12 := inv 1 (by norm_num) 2 (by norm_num)
  rw [s10, ite_eq_right (by norm_num)] at i12
  have i20 := inv 2 (by norm_num) 0 (by norm_num)
  rw [s20, s21, ite_eq_right (by norm_num)] at i20
  have i21 := inv 2 (by norm_num) 1 (by norm_num)
  rw [s20, s21, ite_eq_right (by norm_num)] at i21
  have i22 := inv 2 (by norm_num) 2 (by norm_num)
  rw [s20, s21, ite_eq_left rfl] at i22
  have hS : ∀ w0 w1 w2 : ℝ, 0 ≤ (M.Sm k 0 0 : ℝ) * w0 ^ 2 + (M.Sm k 1 1 : ℝ) * w1 ^ 2 +
      (M.Sm k 2 2 : ℝ) * w2 ^ 2 + 2 * ((M.Sm k 0 1 : ℝ) * w0 * w1 + (M.Sm k 0 2 : ℝ) * w0 * w2 +
        (M.Sm k 1 2 : ℝ) * w1 * w2) := fun w0 w1 w2 =>
    quad_nonneg _ _ _ _ _ _ (M.d0 k) (M.d1 k) (M.l21 k) (M.d2 k) w0 w1 w2
      (by exact_mod_cast F.d0_pos) (by exact_mod_cast F.d1_pos) (by exact_mod_cast F.d2_pos)
      (by simp [Mesh.d0]) (by simp only [Mesh.d1]; push_cast; ring)
      (by simp only [Mesh.l21]; push_cast; ring) (by simp only [Mesh.d2]; push_cast; ring)
  have key := work_le (M.C k 0 0) (M.C k 0 1) (M.C k 0 2) (M.C k 1 0) (M.C k 1 1) (M.C k 1 2)
    (M.C k 2 0) (M.C k 2 1) (M.C k 2 2) (M.Sm k 0 0) (M.Sm k 0 1) (M.Sm k 0 2) (M.Sm k 1 1)
    (M.Sm k 1 2) (M.Sm k 2 2) (Poly2.ev (M.tau k 0) z) (Poly2.ev (M.tau k 1) z)
    (Poly2.ev (M.tau k 2) z) (S.ε k z 0) (S.ε k z 1) (S.ε k z 2)
    i00 i01 i02 i10 i11 i12 i20 i21 i22 hS
  have hq : Poly2.ev (M.q k) z = (M.Sm k 0 0 : ℝ) * Poly2.ev (M.tau k 0) z ^ 2 +
      (M.Sm k 1 1 : ℝ) * Poly2.ev (M.tau k 1) z ^ 2 +
      (M.Sm k 2 2 : ℝ) * Poly2.ev (M.tau k 2) z ^ 2 +
      2 * ((M.Sm k 0 1 : ℝ) * Poly2.ev (M.tau k 0) z * Poly2.ev (M.tau k 1) z +
        (M.Sm k 0 2 : ℝ) * Poly2.ev (M.tau k 0) z * Poly2.ev (M.tau k 2) z +
        (M.Sm k 1 2 : ℝ) * Poly2.ev (M.tau k 1) z * Poly2.ev (M.tau k 2) z) := by
    simp only [Mesh.q, ev_add, ev_smul, ev_mul]
    push_cast
    ring
  have hw : work (M.C k) (S.ε k z) (S.ε k z) =
      ((M.C k 0 0 : ℝ) * S.ε k z 0 + (M.C k 0 1 : ℝ) * S.ε k z 1 + (M.C k 0 2 : ℝ) * S.ε k z 2) *
          S.ε k z 0 +
        ((M.C k 1 0 : ℝ) * S.ε k z 0 + (M.C k 1 1 : ℝ) * S.ε k z 1 +
          (M.C k 1 2 : ℝ) * S.ε k z 2) * S.ε k z 1 +
        ((M.C k 2 0 : ℝ) * S.ε k z 0 + (M.C k 2 1 : ℝ) * S.ε k z 1 +
          (M.C k 2 2 : ℝ) * S.ε k z 2) * S.ε k z 2 := by
    simp only [work, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  rw [hq, hw]
  linarith

/-- **The identity behind the bound**, on triangle `k`: the energy density of the error is the
work of the true stress on the error minus the work of the loads, minus the divergence terms of
the balanced stress times the error, plus the work of the stress mismatch on the strain of the
error. -/
lemma ident (h : M.ok = true) {k : ℕ} (hk : k < M.n) (z : ℝ × ℝ) :
    work (M.C k) (S.ε k z) (S.ε k z) =
      (work (M.C k) (strain (S.u1' z) (S.u2' z)) (S.ε k z) -
          (Poly2.ev (M.bx k) z * S.e1 k z + Poly2.ev (M.by_ k) z * S.e2 k z)) -
        (((Poly2.ev (dx (M.sxx k)) z + Poly2.ev (dy (M.sxy k)) z) * S.e1 k z +
            (Poly2.ev (M.sxx k) z * S.d1 k z (1, 0) + Poly2.ev (M.sxy k) z * S.d1 k z (0, 1))) +
          ((Poly2.ev (dx (M.sxy k)) z + Poly2.ev (dy (M.syy k)) z) * S.e2 k z +
            (Poly2.ev (M.sxy k) z * S.d2 k z (1, 0) + Poly2.ev (M.syy k) z * S.d2 k z (0, 1)))) +
        (S.ε k z 0 * Poly2.ev (M.tau k 0) z + S.ε k z 1 * Poly2.ev (M.tau k 1) z +
          S.ε k z 2 * Poly2.ev (M.tau k 2) z) := by
  have F := M.facts h hk
  have hbx := F.balx z
  have hby := F.baly z
  simp only [work, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ε, strain, d1_10,
    d1_01, d2_10, d2_01, Mesh.tau, Mesh.ceps, Mesh.sig, Mesh.eps, HyperTri.Mesh.ev_sub2, ev_add,
    ev_smul, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
  linear_combination (S.e1 k z) * hbx + (S.e2 k z) * hby

/-- **The energy of the error is at most `η²`**: if the checks pass (`ok`), then for the true
displacement `u`, whatever it is, `Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ eta2`. -/
theorem energy_le (h : M.ok = true) : S.energy ≤ M.eta2 := by
  set En : ℕ → ℝ × ℝ → ℝ := fun k z => work (M.C k) (S.ε k z) (S.ε k z)
  set W : ℕ → ℝ × ℝ → ℝ := fun k z => work (M.C k) (strain (S.u1' z) (S.u2' z)) (S.ε k z)
  set fe : ℕ → ℝ × ℝ → ℝ := fun k z =>
    Poly2.ev (M.bx k) z * S.e1 k z + Poly2.ev (M.by_ k) z * S.e2 k z
  set Dx : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (Poly2.ev (dx (M.sxx k)) z + Poly2.ev (dy (M.sxy k)) z) * S.e1 k z +
      (Poly2.ev (M.sxx k) z * S.d1 k z (1, 0) + Poly2.ev (M.sxy k) z * S.d1 k z (0, 1))
  set Dy : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (Poly2.ev (dx (M.sxy k)) z + Poly2.ev (dy (M.syy k)) z) * S.e2 k z +
      (Poly2.ev (M.sxy k) z * S.d2 k z (1, 0) + Poly2.ev (M.syy k) z * S.d2 k z (0, 1))
  set τ : ℕ → ℝ × ℝ → ℝ := fun k z =>
    S.ε k z 0 * Poly2.ev (M.tau k 0) z + S.ε k z 1 * Poly2.ev (M.tau k 1) z +
      S.ε k z 2 * Poly2.ev (M.tau k 2) z
  -- Integrability.
  have iEn : ∀ k < M.n, IntegrableOn (En k) (M.T k) := fun k hk => S.int_work hk
  have iτ : ∀ k < M.n, IntegrableOn (τ k) (M.T k) := fun k hk =>
    ((M.int_mul (S.ε_int hk 0).1 _).add (M.int_mul (S.ε_int hk 1).1 _)).add
      (M.int_mul (S.ε_int hk 2).1 _)
  have iDx : ∀ k < M.n, IntegrableOn (Dx k) (M.T k) := fun k hk => by
    obtain ⟨⟨a1, _⟩, ⟨b1, _⟩, _, _⟩ := S.parts hk
    have h1 := M.int_cont (((Poly2.continuous_ev (dx (M.sxx k))).add
      (Poly2.continuous_ev (dy (M.sxy k)))).continuousOn.mul (S.e1_cont hk))
    have h2 := (M.int_mul a1 (M.sxx k)).add (M.int_mul b1 (M.sxy k))
    refine (h1.add h2).congr_fun (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Dx]; ring
  have iDy : ∀ k < M.n, IntegrableOn (Dy k) (M.T k) := fun k hk => by
    obtain ⟨_, _, ⟨c1, _⟩, ⟨d1, _⟩⟩ := S.parts hk
    have h1 := M.int_cont (((Poly2.continuous_ev (dx (M.sxy k))).add
      (Poly2.continuous_ev (dy (M.syy k)))).continuousOn.mul (S.e2_cont hk))
    have h2 := (M.int_mul c1 (M.sxy k)).add (M.int_mul d1 (M.syy k))
    refine (h1.add h2).congr_fun (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Dy]; ring
  have ife : ∀ k < M.n, IntegrableOn (fe k) (M.T k) := fun k hk =>
    M.int_cont (((Poly2.continuous_ev _).continuousOn.mul (S.e1_cont hk)).add
      ((Poly2.continuous_ev _).continuousOn.mul (S.e2_cont hk)))
  have iq : ∀ k, IntegrableOn (fun z => Poly2.ev (M.q k) z) (M.T k) := fun k => M.int_poly k _
  have id : ∀ k < M.n, ∀ z, En k z = (W k z - fe k z) - (Dx k z + Dy k z) + τ k z :=
    fun k hk z => S.ident h hk z
  have iW : ∀ k < M.n, IntegrableOn (W k) (M.T k) := fun k hk => by
    refine ((((iEn k hk).add ((iDx k hk).add (iDy k hk))).sub (iτ k hk)).add
      (ife k hk)).congr_fun (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.sub_apply, id k hk z]; ring
  -- The divergence terms are the flows through the sides.
  have hD : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, (Dx k z + Dy k z) =
      ∑ k ∈ Finset.range M.n, ∑ i ∈ Finset.range 3, M.bd k i (S.e1 k) (S.e2 k) := by
    rw [← S.sides_eq h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have F := M.facts h hk
    rw [integral_add (iDx k hk) (iDy k hk)]
    have hx := M.div_row (w' := S.d1 k) F.J_pos (M.sxx k) (M.sxy k) (S.e1_cont hk)
      (fun z hz => (S.diff1 k hk z hz).sub (hasFDerivAt_ev (M.ux k) z)) (S.parts hk).1.1
      (S.parts hk).2.1.1
    have hy := M.div_row (w' := S.d2 k) F.J_pos (M.sxy k) (M.syy k) (S.e2_cont hk)
      (fun z hz => (S.diff2 k hk z hz).sub (hasFDerivAt_ev (M.uy k) z)) (S.parts hk).2.2.1.1
      (S.parts hk).2.2.2.1
    simp only [Dx, Dy]
    rw [hx, hy]
    simp only [Sd]
    ring
  have hWf : ∑ k ∈ Finset.range M.n, ((∫ z in M.T k, W k z) - ∫ z in M.T k, fe k z) =
      ∑ k ∈ Finset.range M.n, ∑ i ∈ Finset.range 3, M.bd k i (S.e1 k) (S.e2 k) := by
    rw [Finset.sum_sub_distrib, S.weak_e h]
    ring
  -- The energy is the sum of the integrals of `τ`.
  have hE : S.energy = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, τ k z := by
    have : ∀ k ∈ Finset.range M.n, ∫ z in M.T k, En k z =
        ((∫ z in M.T k, W k z) - ∫ z in M.T k, fe k z) -
          (∫ z in M.T k, (Dx k z + Dy k z)) + ∫ z in M.T k, τ k z := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h0 : IntegrableOn (fun z => W k z - fe k z) (M.T k) := (iW k hk).sub (ife k hk)
      have iD2 : IntegrableOn (fun z => Dx k z + Dy k z) (M.T k) := (iDx k hk).add (iDy k hk)
      have h1 : IntegrableOn (fun z => W k z - fe k z - (Dx k z + Dy k z)) (M.T k) := h0.sub iD2
      calc ∫ z in M.T k, En k z =
            ∫ z in M.T k, ((W k z - fe k z - (Dx k z + Dy k z)) + τ k z) :=
            setIntegral_congr_fun (M.T_meas k) fun z _ => id k hk z
        _ = (∫ z in M.T k, (W k z - fe k z - (Dx k z + Dy k z))) + ∫ z in M.T k, τ k z :=
            integral_add h1 (iτ k hk)
        _ = ((∫ z in M.T k, (W k z - fe k z)) - ∫ z in M.T k, (Dx k z + Dy k z)) +
              ∫ z in M.T k, τ k z := by
            rw [integral_sub h0 iD2]
        _ = _ := by rw [integral_sub (iW k hk) (ife k hk)]
    rw [energy, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hWf,
      hD]
    ring
  -- Each `τ` is at most half of `q` plus half of the energy density.
  have hτ : ∀ k < M.n, ∫ z in M.T k, τ k z ≤
      (∫ z in M.T k, Poly2.ev (M.q k) z) / 2 + (∫ z in M.T k, En k z) / 2 := by
    intro k hk
    rw [← integral_div, ← integral_div,
      ← integral_add ((iq k).div_const 2) ((iEn k hk).div_const 2)]
    exact setIntegral_mono (iτ k hk) (((iq k).div_const 2).add ((iEn k hk).div_const 2))
      fun z => S.tau_le h hk z
  -- The bound, computed with fractions.
  have hη : (M.eta2 : ℝ) = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Poly2.ev (M.q k) z := by
    rw [Mesh.eta2, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (integral_tri _ (M.facts h (Finset.mem_range.1 hk)).J_pos).symm
  have hsum := Finset.sum_le_sum fun k hk => hτ k (Finset.mem_range.1 hk)
  rw [← hE, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hη] at hsum
  have : S.energy = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, En k z := rfl
  rw [← this] at hsum
  linarith

end Sol

end ElasTri

end Englib
