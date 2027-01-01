/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTet.Defs
public import Englib.Core.FiniteElement.ElasBrick
public import Englib.Core.FiniteElement.Tet

/-!
# A proved bound on the error of 3D linear elasticity on tetrahedra (constitutive relation error)

The model: a solid made of tetrahedra, with small displacements and a linear elastic material in
each one (stress `σ = C ε − l`, with `C` any symmetric positive definite 6 × 6 matrix in Voigt's
notation, so isotropic and anisotropic materials alike). The load on the strain `l` is usually 0;
for a part heated by `T` it is `C α T`, the stress that would stop the expansion. The solid
carries a load `b` per unit of volume, a polynomial in each tetrahedron. On each face on the
surface, each part of the displacement (along `x`, `y`, `z`) is either fixed (`u = g` there, `g` a
polynomial) or loaded by a force spread evenly over the face (0 for a free face).

A solver gives a displacement `u_h`, a polynomial in each tetrahedron, and a *balanced stress* `σ̂`,
six polynomials in each one. The checker verifies, exactly with fractions:
* each tetrahedron has its corners in the right order (`J > 0`); the compliance `S` of each material
  satisfies `S C = I` and `S = L D Lᵀ` with every pivot `D ≥ 0`;
* balance: `div (σ̂ − l) + b = 0` in each tetrahedron;
* on a face shared by two tetrahedra: they have the same three corners there, `u_h` is the same on
  both, and so is the traction of `σ̂ − l`;
* on a face on the surface, part by part: `u_h = g` where fixed; the traction carries the given
  force where loaded.

Then, for the true displacement `u`, whatever it is, the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `η² = Σ ∫ (σ̂ − C ε(u_h)) · S (σ̂ − C ε(u_h))`, a
fraction computed exactly (`Sol.energy_le`): the constitutive relation error, the vector form of the
bound of Prager and Synge.

What "the true displacement" means here (`Sol`): each part is continuous on each closed tetrahedron
and has a derivative inside, whose parts have finite integral and finite energy, `u = g` where
fixed, and the model holds in the usual weak sense (`Sol.weak`, the principle of virtual work). The
strains may blow up near corners, edges and faces, as they do along a re-entrant edge.

What is not checked here: that the tetrahedra do not overlap and fill the intended solid once; that
the model fits a real body. Small displacements and a linear material are simplifications: this says
nothing about the strength or the safety of a real part.

## Main definitions

* `ElasTet.Mesh`: the data; `Mesh.ok`: the exact checks; `Mesh.eta2`: the bound.
* `ElasTet.Mesh.eta2Par`: the bound as checkers compute it (`Mesh.eta2_le_eta2Par`).
* `ElasTet.Sol`: a true displacement of the model on the mesh.

## Main statements

* `ElasTet.Sol.energy_le`: **the energy of the error is at most `eta2`**.

## Summary

- Contents: error bounds for 3D linear elasticity on meshes of tetrahedra, with thermal expansion
- Results: **the energy of the error is at most a number the checker computes exactly**,
  whatever the true displacement; its strains may blow up near edges and corners

## Field

400507 (Structural engineering).

## Tags

finite elements, elasticity, error bound, a posteriori, constitutive relation error, tetrahedra,
Prager–Synge, thermal expansion
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap Matrix

namespace Englib

open DivTet

open PolyTet (pt ev_onFace integral_mul)

namespace ElasTet

open HyperTet (fc Pt)
open HyperTet.Mesh (ev_sub3 ev_flux face_turned)
open ElasBrick (vi ua strain work work_le dP dP_ua)

lemma E_ua (j : Fin 3) : E j = ua j := by
  fin_cases j <;> simp [E, ua, Div3.ux, Div3.uy, Div3.uz]

namespace Mesh

variable (M : Mesh)

/-- **`near` is the mesh itself.** -/
theorem near_eq (k : ℕ) : M.near k = M := by
  simp only [near, Par.near4_eq, Par.near6_eq]

theorem okPar_eq : M.okPar = M.ok := by
  simp only [okPar, near_eq, ok]; rw [Par.all_eq]

/-- **The bound** `η² = Σ ∫ (σ̂ − C ε(u_h)) · S (σ̂ − C ε(u_h))` over the tetrahedra, computed with
fractions. -/
def eta2 : ℚ := ∑ k ∈ Finset.range M.n, M.share k

theorem eta2_le_eta2Par : M.eta2 ≤ M.eta2Par := by
  simp only [eta2Par, near_eq, Par.sum_range, eta2]
  exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _

/-! ### What the checks say, for real numbers -/

/-- Tetrahedron `k`, closed. -/
noncomputable def T (k : ℕ) : Set P3 :=
  tet (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (pt (M.p k 3))

/-- The inside of tetrahedron `k`. -/
noncomputable def TO (k : ℕ) : Set P3 :=
  tetO (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (pt (M.p k 3))

/-- The point at position `v` (in the reference triangle) on face `i` of tetrahedron `k`. -/
noncomputable def on (k i : ℕ) (v : ℝ × ℝ) : P3 :=
  fp (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) v

/-- `(Q − P) × (R − P)` for face `i` of tetrahedron `k`. -/
noncomputable def nrm (k i : ℕ) : P3 :=
  cross (pt (M.fQ k i) - pt (M.fP k i)) (pt (M.fR k i) - pt (M.fP k i))

/-- What `ok` says about one face, for the part along axis `a`. -/
structure PartFacts (k i a : ℕ) : Prop where
  nbr_u : M.kind k i = 0 → ∀ v : ℝ × ℝ,
    Poly3.ev (M.u k a) (M.on k i v) = Poly3.ev (M.u (M.nbr k i).1 a) (M.on k i v)
  nbr_s : M.kind k i = 0 → ∀ v : ℝ × ℝ,
    dot (fun j => Poly3.ev (HyperTet.Mesh.sub3 (M.r k (vi a j)) (M.r (M.nbr k i).1 (vi a j))))
      (M.nrm k i) (M.on k i v) = 0
  fixed : M.kind k i ≠ 0 → M.fix k i a = true → ∀ v : ℝ × ℝ,
    Poly3.ev (M.u k a) (M.on k i v) = Poly3.ev (M.g k i a) (M.on k i v)
  loaded : M.kind k i ≠ 0 → M.fix k i a = false → ∀ v : ℝ × ℝ,
    dot (fun j => Poly3.ev (M.r k (vi a j))) (M.nrm k i) (M.on k i v) = 2 * M.t k i a

lemma partFacts {k i a : ℕ} (h : M.partOk k i a = true) : M.PartFacts k i a := by
  unfold partOk at h
  by_cases h0 : M.kind k i = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true] at h
    refine ⟨fun _ v => ?_, fun _ v => ?_, fun h => absurd h0 h, fun h => absurd h0 h⟩
    · have := Poly2.ev_eq_zero_of_isZero _ h.1 v
      rw [ev_onFace, ev_sub3] at this
      exact sub_eq_zero.1 this
    · have := Poly2.ev_eq_zero_of_isZero _ h.2 v
      rw [ev_flux] at this
      exact this
  · rw [ite_eq_right h0] at h
    cases hf : M.fix k i a
    · rw [ite_eq_right (by simp [hf])] at h
      refine ⟨fun h => absurd h h0, fun h => absurd h h0, fun _ h => by simp [hf] at h,
        fun _ _ v => ?_⟩
      have := Poly2.ev_eq_zero_of_isZero _ h v
      rw [Poly2.ev_add, ev_flux] at this
      simp only [Poly2.ev, Poly.ev, mul_zero, add_zero] at this
      push_cast at this
      exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)
    · rw [ite_eq_left hf] at h
      refine ⟨fun h => absurd h h0, fun h => absurd h h0, fun _ _ v => ?_,
        fun _ h => by simp [hf] at h⟩
      have := Poly2.ev_eq_zero_of_isZero _ h v
      rw [ev_onFace, ev_sub3] at this
      exact sub_eq_zero.1 this

/-- What `ok` says about one face. -/
structure FaceFacts (k i : ℕ) : Prop where
  kind_le : M.kind k i ≤ 1
  nbr_lt : M.kind k i = 0 → (M.nbr k i).1 < M.n ∧ (M.nbr k i).2 < 4
  nbr_nbr : M.kind k i = 0 → M.nbr (M.nbr k i).1 (M.nbr k i).2 = (k, i)
  nbr_kind : M.kind k i = 0 → M.kind (M.nbr k i).1 (M.nbr k i).2 = 0
  nbr_turned : M.kind k i = 0 → HyperTet.Mesh.turned (M.fP k i) (M.fQ k i) (M.fR k i)
    (M.fP (M.nbr k i).1 (M.nbr k i).2) (M.fQ (M.nbr k i).1 (M.nbr k i).2)
    (M.fR (M.nbr k i).1 (M.nbr k i).2) = true
  part : ∀ a < 3, M.PartFacts k i a

lemma faceFacts {k i : ℕ} (h : M.faceOk k i = true) : M.FaceFacts k i := by
  simp only [faceOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h, a0⟩, a1⟩, a2⟩ := h
  have hp : ∀ a < 3, M.PartFacts k i a := fun a ha => by
    interval_cases a
    · exact M.partFacts a0
    · exact M.partFacts a1
    · exact M.partFacts a2
  by_cases h0 : M.kind k i = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨by omega, fun _ => ⟨h1, h2⟩, fun _ => h3, fun _ => h4, fun _ => h5, hp⟩
  · rw [ite_eq_right h0] at h
    have h1 := of_decide_eq_true h
    exact ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
      fun h => absurd h h0, hp⟩

/-- What `ok` says about one tetrahedron, for real numbers. -/
structure TetFacts (k : ℕ) : Prop where
  J_pos : 0 < J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (pt (M.p k 3))
  mat : M.matOk (M.mat k) = true
  bal : ∀ a < 3, ∀ w, Poly3.ev (Poly3.dx (M.r k (vi a 0))) w +
    Poly3.ev (Poly3.dy (M.r k (vi a 1))) w + Poly3.ev (Poly3.dz (M.r k (vi a 2))) w +
      Poly3.ev (M.b k a) w = 0
  face : ∀ i < 4, M.FaceFacts k i

lemma facts (h : M.ok = true) {k : ℕ} (hk : k < M.n) : M.TetFacts k := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have ht := h.2 k hk
  simp only [tetOk, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hJ, hm⟩, b0⟩, b1⟩, b2⟩, s0⟩, s1⟩, s2⟩, s3⟩ := ht
  have one : ∀ a, Poly3.isZero (M.bal k a) = true → ∀ w,
      Poly3.ev (Poly3.dx (M.r k (vi a 0))) w + Poly3.ev (Poly3.dy (M.r k (vi a 1))) w +
        Poly3.ev (Poly3.dz (M.r k (vi a 2))) w + Poly3.ev (M.b k a) w = 0 := fun a hb w => by
    have := Poly3.ev_eq_zero_of_isZero _ hb w
    simp only [bal, Poly3.ev_add] at this
    linarith
  refine ⟨?_, h.1 _ hm, fun a ha => ?_, fun i hi => ?_⟩
  · have e : J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (pt (M.p k 3)) =
        ((HyperTet.Mesh.Jq (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3) : ℚ) : ℝ) := by
      simp only [J, det3, cross, HyperTet.Mesh.Jq, HyperTet.Mesh.crossQ, pt, Prod.fst_sub,
        Prod.snd_sub]
      push_cast; ring
    rw [e]; exact_mod_cast hJ
  · interval_cases a
    · exact one 0 b0
    · exact one 1 b1
    · exact one 2 b2
  · interval_cases i
    · exact M.faceFacts s0
    · exact M.faceFacts s1
    · exact M.faceFacts s2
    · exact M.faceFacts s3

/-! ### Integrals over a tetrahedron -/

lemma T_compact (k : ℕ) : IsCompact (M.T k) := tet_compact _ _ _ _

lemma T_meas (k : ℕ) : MeasurableSet (M.T k) := (M.T_compact k).isClosed.measurableSet

lemma int_cont {k : ℕ} {h : P3 → ℝ} (hh : ContinuousOn h (M.T k)) : IntegrableOn h (M.T k) :=
  hh.integrableOn_compact (M.T_compact k)

lemma int_mul {k : ℕ} {h : P3 → ℝ} (hh : IntegrableOn h (M.T k)) (p : HyperTet.Poly) :
    IntegrableOn (fun w => h w * Poly3.ev p w) (M.T k) :=
  hh.mul_continuousOn (Poly3.continuous_ev p).continuousOn (M.T_compact k)

lemma int_poly (k : ℕ) (p : HyperTet.Poly) : IntegrableOn (fun w => Poly3.ev p w) (M.T k) :=
  M.int_cont (Poly3.continuous_ev p).continuousOn

/-- Two functions of finite integral and finite energy: their product has a finite integral
(`|f g| ≤ f² + g²`). -/
lemma int_mul2 {k : ℕ} {f g : P3 → ℝ} (hf : IntegrableOn f (M.T k))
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

/-- A sum of two functions of finite energy has finite energy. -/
lemma int_sq_add {k : ℕ} {f g : P3 → ℝ} (hf : IntegrableOn f (M.T k))
    (hg : IntegrableOn g (M.T k)) (hf2 : IntegrableOn (fun z => f z ^ 2) (M.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) :
    IntegrableOn (fun z => (f z + g z) ^ 2) (M.T k) := by
  have h := (hf2.add hg2).add ((M.int_mul2 hf hg hf2 hg2).const_mul 2)
  refine h.congr_fun (fun z _ => ?_) (M.T_meas k)
  simp only [Pi.add_apply]; ring

/-- A function of finite integral and finite energy minus a polynomial: finite energy. -/
lemma sq_sub {k : ℕ} {g : P3 → ℝ} (hg : IntegrableOn g (M.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) (p : HyperTet.Poly) :
    IntegrableOn (fun z => (g z - Poly3.ev p z) ^ 2) (M.T k) := by
  have h := M.int_sq_add hg ((M.int_poly k p).neg) hg2
    (by simpa only [Pi.neg_apply, neg_sq] using
          M.int_cont (k := k) (h := fun z => Poly3.ev p z ^ 2)
            ((Poly3.continuous_ev p).pow 2).continuousOn)
  refine h.congr_fun (fun z _ => ?_) (M.T_meas k)
  simp only [Pi.neg_apply, sub_eq_add_neg]

/-! ### The material and the density of the bound -/

/-- The stiffness in tetrahedron `k`. -/
def Ck (k : ℕ) : Fin 6 → Fin 6 → ℚ := M.C (M.mat k)

/-- The compliance in tetrahedron `k`, a real matrix. -/
noncomputable def Sr (k : ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (MatQ.asMat (M.S (M.mat k))).map Rat.cast

/-- What `matOk` says, for real matrices: `S C = I`, `S` symmetric and positive semidefinite. -/
lemma mat_real {k : ℕ} (h : M.matOk (M.mat k) = true) :
    M.Sr k * (MatQ.asMat (M.Ck k)).map Rat.cast = 1 ∧ (M.Sr k)ᵀ = M.Sr k ∧
      ∀ x, 0 ≤ quadForm (M.Sr k) x := by
  unfold matOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [MatQ.same_iff, MatQ.mul_eq, MatQ.one_eq] at h1
  have h1' : MatQ.asMat (M.S (M.mat k)) * MatQ.asMat (M.C (M.mat k)) = 1 := h1
  have p := (MatQ.psdCert_iff.1 h2).map_rat (K := ℝ)
  refine ⟨?_, p.transpose_eq, p.nonneg⟩
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h1'
  simpa [Sr, Ck, RingHom.map_mul] using this

lemma ev_comb (c : Fin 6 → ℚ) (f : ℕ → HyperTet.Poly) (w : P3) :
    Poly3.ev (comb c f) w = ∑ j, (c j : ℝ) * Poly3.ev (f j) w := by
  rw [comb, ElasBrick.ev_foldr _ _ (fun j : Fin 6 => (c j : ℝ) * Poly3.ev (f j) w) w
    (fun j acc => by rw [Poly3.ev_add, Poly3.ev_smul]), Fin.sum_univ_def]

/-- The strain of the finite element displacement is that of its derivatives. -/
lemma ev_eps (k i : ℕ) (w : P3) :
    Poly3.ev (M.eps k i) w = strain (fun r => dP (M.u k r) w) i := by
  unfold eps strain
  split_ifs <;> simp [dP_ua, ElasBrick.Mesh.dAx, Poly3.ev_add]

/-- The density of the bound, `τ · S τ` with `τ = σ̂ − C ε(u_h)`. -/
noncomputable def qd (k : ℕ) (w : P3) : ℝ :=
  quadForm (M.Sr k) fun v => Poly3.ev (M.tau k v) w

lemma qd_eq (k : ℕ) (w : P3) : M.qd k w =
    ∑ v, Poly3.ev (M.tau k v) w *
      Poly3.ev (comb (M.S (M.mat k) v) fun j => if h : j < 6 then M.tau k ⟨j, h⟩ else []) w := by
  simp only [qd, quadForm, dotProduct, mulVec, Sr, ev_comb, MatQ.asMat]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1

lemma qd_int (k : ℕ) : IntegrableOn (M.qd k) (M.T k) := by
  refine M.int_cont (Continuous.continuousOn ?_)
  rw [show M.qd k = _ from funext (M.qd_eq k)]
  exact continuous_finsetSum _ fun v _ => (Poly3.continuous_ev _).mul (Poly3.continuous_ev _)

lemma foldr_sum {α : Type} (l : List α) (f : α → ℚ) :
    l.foldr (fun v acc => f v + acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- `share` is the integral of the density. -/
lemma share_eq {k : ℕ} (hF : M.TetFacts k) : (M.share k : ℝ) = ∫ w in M.T k, M.qd k w := by
  have e : M.share k = ∑ v : Fin 6, M.mulOn k (M.tau k v)
      (comb (M.S (M.mat k) v) fun j => if h : j < 6 then M.tau k ⟨j, h⟩ else []) := by
    simp only [share, Par.near6_eq]
    rw [foldr_sum, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [dite_eq_left v.isLt]
    rfl
  simp only [qd_eq]
  have hi : ∀ v ∈ (Finset.univ : Finset (Fin 6)), IntegrableOn (fun w =>
      Poly3.ev (M.tau k v) w * Poly3.ev (comb (M.S (M.mat k) v) fun j =>
        if h : j < 6 then M.tau k ⟨j, h⟩ else []) w) (M.T k) := fun v _ =>
    M.int_cont ((Poly3.continuous_ev _).mul (Poly3.continuous_ev _)).continuousOn
  rw [e, integral_finsetSum _ hi]
  push_cast
  exact Finset.sum_congr rfl fun v _ => (integral_mul _ _ hF.J_pos).symm

/-- The work of the forces on the surface for a displacement with parts `v k a`: over the faces on
the surface, for each part that is not fixed, the force times the average of the displacement on the
face (the reference triangle has area 1/2). -/
noncomputable def forces (v : ℕ → ℕ → P3 → ℝ) : ℝ :=
  ∑ a ∈ Finset.range 3, ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4,
    if M.kind x.1 x.2 = 0 ∨ M.fix x.1 x.2 a = true then 0 else
      ∫ t in DivTri.T0, 2 * (M.t x.1 x.2 a : ℝ) * v x.1 a (M.on x.1 x.2 t)

end Mesh

/-! ### The true displacement -/

/-- Test displacements for the weak form: three parts `v k a` (`a < 3`) on each tetrahedron `k`,
continuous on the closed tetrahedron, with derivatives `v' k a` inside, whose parts have finite
integral and finite energy, the same values on both sides of a shared face, and `0` where the
displacement is fixed. -/
structure Adm (M : Mesh) (v : ℕ → ℕ → P3 → ℝ) (v' : ℕ → ℕ → P3 → P3 →L[ℝ] ℝ) : Prop where
  cont : ∀ k < M.n, ∀ a < 3, ContinuousOn (v k a) (M.T k)
  diff : ∀ k < M.n, ∀ a < 3, ∀ w ∈ M.TO k, HasFDerivAt (v k a) (v' k a w) w
  i1 : ∀ k < M.n, ∀ a < 3, ∀ j < 3, IntegrableOn (fun w => v' k a w (ua j)) (M.T k)
  i2 : ∀ k < M.n, ∀ a < 3, ∀ j < 3, IntegrableOn (fun w => v' k a w (ua j) ^ 2) (M.T k)
  shared : ∀ k < M.n, ∀ i < 4, M.kind k i = 0 → ∀ a < 3, ∀ t ∈ DivTri.T0,
    v k a (M.on k i t) = v (M.nbr k i).1 a (M.on k i t)
  fixed : ∀ k < M.n, ∀ i < 4, M.kind k i ≠ 0 → ∀ a < 3, M.fix k i a = true →
    ∀ t ∈ DivTri.T0, v k a (M.on k i t) = 0

/-- A true displacement of the model on the mesh: parts `u a` (along axis `a`), with derivatives
`u' a`.
* each part is continuous on each closed tetrahedron and has a derivative inside each one (it may
  have a kink where two of them meet, and its strains may blow up near corners, edges and faces);
* the parts of the derivatives have finite integral and finite energy on each tetrahedron;
* `u = g` where the displacement is fixed;
* `weak`: the model holds in the weak sense (the principle of virtual work): for every test
  displacement `v`, `Σ ∫ ε(v) · C ε(u) = Σ ∫ (b · v + l · ε(v)) + (the work of the forces on the
  surface)`. -/
structure Sol (M : Mesh) where
  /-- The true displacement, part along axis `a`. -/
  u : ℕ → P3 → ℝ
  /-- The derivative of `u a`, inside the tetrahedra. -/
  u' : ℕ → P3 → P3 →L[ℝ] ℝ
  cont : ∀ k < M.n, ∀ a < 3, ContinuousOn (u a) (M.T k)
  diff : ∀ k < M.n, ∀ a < 3, ∀ w ∈ M.TO k, HasFDerivAt (u a) (u' a w) w
  i1 : ∀ k < M.n, ∀ a < 3, ∀ j < 3, IntegrableOn (fun w => u' a w (ua j)) (M.T k)
  i2 : ∀ k < M.n, ∀ a < 3, ∀ j < 3, IntegrableOn (fun w => u' a w (ua j) ^ 2) (M.T k)
  fixed : ∀ k < M.n, ∀ i < 4, M.kind k i ≠ 0 → ∀ a < 3, M.fix k i a = true →
    ∀ t ∈ DivTri.T0, u a (M.on k i t) = Poly3.ev (M.g k i a) (M.on k i t)
  weak : ∀ v v', Adm M v v' →
    ∑ k ∈ Finset.range M.n, ∫ w in M.T k,
        work (M.Ck k) (fun i => strain (fun a => u' a w) i)
          (fun i => strain (fun a => v' k a w) i) =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k,
        ((∑ a ∈ Finset.range 3, Poly3.ev (M.b k a) w * v k a w) +
          ∑ i : Fin 6, Poly3.ev (M.l k i) w * strain (fun a => v' k a w) i)) + M.forces v

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- The error `u − u_h` on tetrahedron `k`, part along axis `a`. -/
noncomputable def e (k a : ℕ) (w : P3) : ℝ := S.u a w - Poly3.ev (M.u k a) w

/-- The derivative of the error, part along axis `a`. -/
noncomputable def d (k a : ℕ) (w : P3) : P3 →L[ℝ] ℝ := S.u' a w - dP (M.u k a) w

/-- The strain of the error on tetrahedron `k`. -/
noncomputable def ε (k : ℕ) (w : P3) : Fin 6 → ℝ := fun i => strain (fun a => S.d k a w) i

/-- **The energy of the error**: `Σ ∫ ε(u − u_h) · C ε(u − u_h)` over the tetrahedra. -/
noncomputable def energy : ℝ :=
  ∑ k ∈ Finset.range M.n, ∫ w in M.T k, work (M.Ck k) (S.ε k w) (S.ε k w)

lemma d_ua (k a : ℕ) (w : P3) (j : ℕ) :
    S.d k a w (ua j) = S.u' a w (ua j) - Poly3.ev (ElasBrick.Mesh.dAx j (M.u k a)) w := by
  simp only [d, sub_apply, dP_ua]

variable {k a : ℕ}

lemma e_cont (hk : k < M.n) (ha : a < 3) : ContinuousOn (S.e k a) (M.T k) :=
  (S.cont k hk a ha).sub (Poly3.continuous_ev _).continuousOn

lemma e_diff (hk : k < M.n) (ha : a < 3) {w : P3} (hw : w ∈ M.TO k) :
    HasFDerivAt (S.e k a) (S.d k a w) w :=
  (S.diff k hk a ha w hw).sub (ElasBrick.hasFDerivAt_dP _ w)

/-- The parts of the derivative of the error: finite integral and finite energy. -/
lemma parts (hk : k < M.n) (ha : a < 3) {j : ℕ} (hj : j < 3) :
    IntegrableOn (fun w => S.d k a w (ua j)) (M.T k) ∧
      IntegrableOn (fun w => S.d k a w (ua j) ^ 2) (M.T k) := by
  simp only [d_ua]
  exact ⟨(S.i1 k hk a ha j hj).sub (M.int_poly k _),
    M.sq_sub (S.i1 k hk a ha j hj) (S.i2 k hk a ha j hj) _⟩

/-- Each part of the strain of the error: finite integral and finite energy. -/
lemma ε_int (hk : k < M.n) (i : ℕ) :
    IntegrableOn (fun w => strain (fun a => S.d k a w) i) (M.T k) ∧
      IntegrableOn (fun w => strain (fun a => S.d k a w) i ^ 2) (M.T k) := by
  have P := fun a (ha : a < 3) j (hj : j < 3) => S.parts hk ha hj
  have sum2 : ∀ a j a' j', a < 3 → j < 3 → a' < 3 → j' < 3 →
      IntegrableOn (fun w => S.d k a w (ua j) + S.d k a' w (ua j')) (M.T k) ∧
      IntegrableOn (fun w => (S.d k a w (ua j) + S.d k a' w (ua j')) ^ 2) (M.T k) :=
    fun a j a' j' ha hj ha' hj' => ⟨(P a ha j hj).1.add (P a' ha' j' hj').1,
      M.int_sq_add (P a ha j hj).1 (P a' ha' j' hj').1 (P a ha j hj).2 (P a' ha' j' hj').2⟩
  unfold strain
  split_ifs
  · exact P 0 (by norm_num) 0 (by norm_num)
  · exact P 1 (by norm_num) 1 (by norm_num)
  · exact P 2 (by norm_num) 2 (by norm_num)
  · exact sum2 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sum2 0 2 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sum2 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The energy density of the error has a finite integral on each tetrahedron. -/
lemma int_work (hk : k < M.n) :
    IntegrableOn (fun w => work (M.Ck k) (S.ε k w) (S.ε k w)) (M.T k) := by
  simp only [ElasBrick.Sol.work_eq]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := (M.int_mul2 (S.ε_int hk i).1 (S.ε_int hk j).1 (S.ε_int hk i).2
    (S.ε_int hk j).2).const_mul (M.Ck k i j : ℝ)
  refine IntegrableOn.congr_fun h (fun w _ => ?_) (M.T_meas k)
  simp only [ε]; ring

/-! ### The divergence theorem, one part of the displacement at a time -/

/-- Row `a` of the stress times the part `a` of the error: a field in space. -/
noncomputable def fld (k a : ℕ) (j : Fin 3) (w : P3) : ℝ :=
  Poly3.ev (M.r k (vi a j)) w * S.e k a w

/-- The flow of `fld` out through face `i` of tetrahedron `k`. -/
noncomputable def Sd (a k i : ℕ) : ℝ :=
  face (S.fld k a) (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i))

/-- The divergence of `fld` on tetrahedron `k`. -/
noncomputable def Dv (k a : ℕ) (w : P3) : ℝ :=
  (Poly3.ev (Poly3.dx (M.r k (vi a 0))) w + Poly3.ev (Poly3.dy (M.r k (vi a 1))) w +
    Poly3.ev (Poly3.dz (M.r k (vi a 2))) w) * S.e k a w +
  (Poly3.ev (M.r k (vi a 0)) w * S.d k a w (ua 0) + Poly3.ev (M.r k (vi a 1)) w * S.d k a w (ua 1) +
    Poly3.ev (M.r k (vi a 2)) w * S.d k a w (ua 2))

lemma Dv_int (hk : k < M.n) (ha : a < 3) : IntegrableOn (S.Dv k a) (M.T k) := by
  have h1 := M.int_cont ((((Poly3.continuous_ev (Poly3.dx (M.r k (vi a 0)))).add
    (Poly3.continuous_ev (Poly3.dy (M.r k (vi a 1))))).add
    (Poly3.continuous_ev (Poly3.dz (M.r k (vi a 2))))).continuousOn.mul (S.e_cont hk ha))
  have h2 := fun j (hj : j < 3) => M.int_mul (S.parts hk ha hj).1 (M.r k (vi a j))
  refine IntegrableOn.congr_fun (h1.add (((h2 0 (by norm_num)).add (h2 1 (by norm_num))).add
    (h2 2 (by norm_num)))) (fun w _ => ?_) (M.T_meas k)
  simp only [Pi.add_apply, Pi.mul_apply, Dv]; ring

/-- The divergence theorem for `fld` on tetrahedron `k`. -/
lemma div_k (hk : k < M.n) (ha : a < 3) (hF : M.TetFacts k) :
    ∫ w in M.T k, S.Dv k a w = S.Sd a k 0 + S.Sd a k 1 + S.Sd a k 2 + S.Sd a k 3 := by
  set V' : Fin 3 → P3 → P3 →L[ℝ] ℝ := fun i w =>
    Poly3.ev (M.r k (vi a i)) w • S.d k a w + S.e k a w • dP (M.r k (vi a i)) w with hV'
  have v : ∀ i w (j : Fin 3), V' i w (E j) =
      Poly3.ev (M.r k (vi a i)) w * S.d k a w (ua j) +
        S.e k a w * Poly3.ev (ElasBrick.Mesh.dAx j (M.r k (vi a i))) w := by
    intro i w j
    simp only [hV', add_apply, smul_apply, E_ua, dP_ua, smul_eq_mul]
  have h := integral_div_tet hF.J_pos (V := S.fld k a) (V' := V')
    (fun i => (Poly3.continuous_ev _).continuousOn.mul (S.e_cont hk ha))
    (fun i w hw => (ElasBrick.hasFDerivAt_dP (M.r k (vi a i)) w).mul (S.e_diff hk ha hw))
    (fun i j => by
      have h := (M.int_mul (S.parts hk ha j.isLt).1 (M.r k (vi a i))).add
        (M.int_cont ((S.e_cont hk ha).mul (Poly3.continuous_ev
          (ElasBrick.Mesh.dAx j (M.r k (vi a i)))).continuousOn))
      refine IntegrableOn.congr_fun h (fun w _ => ?_) (M.T_meas k)
      simp only [Pi.add_apply, Pi.mul_apply, v]
      ring)
  refine Eq.trans (setIntegral_congr_fun (M.T_meas k) fun w _ => ?_) h
  simp only [v, Dv, ElasBrick.Mesh.dAx, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- On a shared face, the flows out of the two tetrahedra cancel. -/
lemma Sd_pair (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 4) (ha : a < 3)
    (h0 : M.kind k i = 0) : S.Sd a k i + S.Sd a (M.nbr k i).1 (M.nbr k i).2 = 0 := by
  have F := (M.facts h hk).face i hi
  set k' := (M.nbr k i).1 with hk'
  set i' := (M.nbr k i).2
  have e2 : S.Sd a k' i' =
      -face (S.fld k' a) (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) :=
    face_turned (F.nbr_turned h0)
  have e1 : S.Sd a k i = face (S.fld k' a) (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) := by
    refine setIntegral_congr_fun DivTri.T0_meas fun v _ => ?_
    have hu := (F.part a ha).nbr_u h0 v
    have hf := (F.part a ha).nbr_s h0 v
    rw [← hk'] at hu hf
    simp only [Mesh.on, Mesh.nrm, dot, ev_sub3] at hu hf
    simp only [dot, fld]
    set w := fp (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) v
    have he : S.e k a w = S.e k' a w := by simp only [e, hu]
    simp only [he]
    linear_combination (S.e k' a w) * hf
  rw [e1, e2]; ring

/-- On a face on the surface, the flow is the work of the force on the error (0 where the
displacement is fixed, where the error is 0). -/
lemma Sd_edge (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 4) (ha : a < 3)
    (h0 : M.kind k i ≠ 0) : S.Sd a k i = if M.kind k i = 0 ∨ M.fix k i a = true then 0 else
      ∫ t in DivTri.T0, 2 * (M.t k i a : ℝ) * S.e k a (M.on k i t) := by
  have F := ((M.facts h hk).face i hi).part a ha
  rw [Sd, face, fi]
  cases hf : M.fix k i a
  · rw [ite_eq_right (by simp [h0])]
    refine setIntegral_congr_fun DivTri.T0_meas fun v _ => ?_
    have hl := F.loaded h0 hf v
    simp only [Mesh.on, Mesh.nrm, dot] at hl ⊢
    simp only [fld]
    set w := fp (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) v
    linear_combination (S.e k a w) * hl
  · rw [ite_eq_left (by simp)]
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) DivTri.T0_meas fun v hv => ?_).trans
      (by simp)
    have h3 : S.e k a (M.on k i v) = 0 := by
      rw [e, S.fixed k hk i hi h0 a ha hf v hv, F.fixed h0 hf v, sub_self]
    simp only [Mesh.on] at h3
    simp only [dot, fld, h3, mul_zero, zero_mul, add_zero]

/-- **The flows through all the faces add up to the work of the forces on the surface**: they cancel
on shared faces and are 0 where the displacement is fixed. -/
lemma faces_sum (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, ∑ a ∈ Finset.range 3,
      (S.Sd a k 0 + S.Sd a k 1 + S.Sd a k 2 + S.Sd a k 3) = M.forces S.e := by
  rw [Finset.sum_comm, Mesh.forces]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha := Finset.mem_range.1 ha
  have e : ∑ k ∈ Finset.range M.n, (S.Sd a k 0 + S.Sd a k 1 + S.Sd a k 2 + S.Sd a k 3) =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, S.Sd a x.1 x.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_range_succ]
  rw [e, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have mem : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 4, x.1 < M.n ∧ x.2 < 4 := by
    intro x hx; simpa using hx
  -- What is left of each face.
  set r : ℕ × ℕ → ℝ := fun x => S.Sd a x.1 x.2 -
    if M.kind x.1 x.2 = 0 ∨ M.fix x.1 x.2 a = true then 0 else
      ∫ t in DivTri.T0, 2 * (M.t x.1 x.2 a : ℝ) * S.e x.1 a (M.on x.1 x.2 t) with hr
  have r0 : ∀ x : ℕ × ℕ, M.kind x.1 x.2 = 0 → r x = S.Sd a x.1 x.2 := fun x h0 => by
    simp only [hr]; rw [ite_eq_left (Or.inl h0), sub_zero]
  have g1 : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 4,
      r x + r (if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x) = 0 := by
    intro x hx
    obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (M.facts h hk).face x.2 hi
      rw [ite_eq_left h0, r0 x h0, r0 _ (F.nbr_kind h0)]
      exact S.Sd_pair h hk hi ha h0
    · have : r x = 0 := sub_eq_zero.2 (S.Sd_edge h hk hi ha h0)
      rw [ite_eq_right h0, this, add_zero]
  refine Finset.sum_involution (fun x _ => if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x)
    g1 (fun x hx hne heq => hne ?_) (fun x hx => ?_) (fun x hx => ?_)
  · have := g1 x hx
    rw [heq] at this
    linarith
  · obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (M.facts h hk).face x.2 hi
      rw [ite_eq_left h0]
      simpa using F.nbr_lt h0
    · rw [ite_eq_right h0]; exact hx
  · obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (M.facts h hk).face x.2 hi
      simp only [ite_eq_left h0, F.nbr_kind h0, F.nbr_nbr h0, ite_true]
    · simp only [ite_eq_right h0]

/-- The load density on the error: `b · e + l · ε(e)`. -/
noncomputable def fe (k : ℕ) (w : P3) : ℝ :=
  (∑ a ∈ Finset.range 3, Poly3.ev (M.b k a) w * S.e k a w) +
    ∑ i : Fin 6, Poly3.ev (M.l k i) w * S.ε k w i

/-- The weak form, used with the error `u − u_h` as the test displacement. -/
lemma weak_e (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, ∫ w in M.T k,
        work (M.Ck k) (fun i => strain (fun a => S.u' a w) i) (S.ε k w) =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k, S.fe k w) + M.forces S.e := by
  have adm : Adm M (fun k a => S.e k a) (fun k a => S.d k a) := by
    refine ⟨fun k hk a ha => S.e_cont hk ha, fun k hk a ha w hw => S.e_diff hk ha hw,
      fun k hk a ha j hj => (S.parts hk ha hj).1, fun k hk a ha j hj => (S.parts hk ha hj).2,
      ?_, ?_⟩
    · intro k hk i hi h0 a ha t _
      simp only [e, (((M.facts h hk).face i hi).part a ha).nbr_u h0 t]
    · intro k hk i hi h0 a ha hf t ht
      simp only [e, S.fixed k hk i hi h0 a ha hf t ht,
        (((M.facts h hk).face i hi).part a ha).fixed h0 hf t, sub_self]
  exact S.weak _ _ adm

/-! ### The bound -/

/-- **The identity behind the bound**, on tetrahedron `k`: the energy density of the error is the
work of the true stress on the error minus the work of the loads, minus the divergence of the
balanced stress times the error, plus the work of the stress mismatch on the strain of the
error. -/
lemma ident (h : M.ok = true) {k : ℕ} (hk : k < M.n) (w : P3) :
    work (M.Ck k) (S.ε k w) (S.ε k w) =
      (work (M.Ck k) (fun i => strain (fun a => S.u' a w) i) (S.ε k w) - S.fe k w) -
        (S.Dv k 0 w + S.Dv k 1 w + S.Dv k 2 w) +
        (fun v => Poly3.ev (M.tau k v) w) ⬝ᵥ S.ε k w := by
  have F := M.facts h hk
  set eh : Fin 6 → ℝ := fun i => Poly3.ev (M.eps k i) w
  have key1 : ∀ i : Fin 6, strain (fun a => S.u' a w) i = S.ε k w i + eh i := by
    intro i
    simp only [ε, eh, Mesh.ev_eps, strain, d, sub_apply]
    split_ifs <;> ring
  have hW : work (M.Ck k) (fun i => strain (fun a => S.u' a w) i) (S.ε k w) =
      work (M.Ck k) (S.ε k w) (S.ε k w) + work (M.Ck k) eh (S.ε k w) := by
    simp only [ElasBrick.Sol.work_eq, key1, mul_add, Finset.sum_add_distrib]
  have hT : (fun v => Poly3.ev (M.tau k v) w) ⬝ᵥ S.ε k w =
      (∑ v : Fin 6, Poly3.ev (M.s k v) w * S.ε k w v) - work (M.Ck k) eh (S.ε k w) := by
    have ht : ∀ v : Fin 6, Poly3.ev (M.tau k v) w =
        Poly3.ev (M.s k v) w - ∑ j, (M.Ck k v j : ℝ) * eh j := by
      intro v
      simp only [Mesh.tau, ev_sub3, Mesh.ev_comb, eh, Mesh.Ck]
    simp only [dotProduct, ht, ElasBrick.Sol.work_eq, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
  have hb := fun a ha => F.bal a ha w
  have b0 := hb 0 (by norm_num)
  have b1 := hb 1 (by norm_num)
  have b2 := hb 2 (by norm_num)
  norm_num [vi] at b0 b1 b2
  have hr : ∀ v, Poly3.ev (M.r k v) w = Poly3.ev (M.s k v) w - Poly3.ev (M.l k v) w :=
    fun v => ev_sub3 _ _ _
  have hD : S.Dv k 0 w + S.Dv k 1 w + S.Dv k 2 w =
      (∑ v : Fin 6, Poly3.ev (M.s k v) w * S.ε k w v) - S.fe k w := by
    simp only [Dv, fe, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Fin.sum_univ_six, ε, strain, vi]
    norm_num [hr]
    linear_combination (S.e k 0 w) * b0 + (S.e k 1 w) * b1 + (S.e k 2 w) * b2
  rw [hW, hT, hD]
  ring

/-- **The pointwise inequality on tetrahedron `k`**: the work of the stress mismatch on the strain
of the error is at most half the density of the bound plus half the energy density. -/
lemma tau_le (h : M.ok = true) {k : ℕ} (hk : k < M.n) (w : P3) :
    (fun v => Poly3.ev (M.tau k v) w) ⬝ᵥ S.ε k w ≤
      M.qd k w / 2 + work (M.Ck k) (S.ε k w) (S.ε k w) / 2 := by
  obtain ⟨hSC, hT, hS⟩ := M.mat_real (M.facts h hk).mat
  exact work_le hSC hT hS (fun v => Poly3.ev (M.tau k v) w) (S.ε k w)

/-- **The energy of the error is at most `η²`**: if the checks pass (`ok`), then for the true
displacement `u`, whatever it is, `Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ eta2`. -/
theorem energy_le (h : M.ok = true) : S.energy ≤ M.eta2 := by
  set En : ℕ → P3 → ℝ := fun k w => work (M.Ck k) (S.ε k w) (S.ε k w)
  set W : ℕ → P3 → ℝ := fun k w =>
    work (M.Ck k) (fun i => strain (fun a => S.u' a w) i) (S.ε k w)
  set τ : ℕ → P3 → ℝ := fun k w => (fun v => Poly3.ev (M.tau k v) w) ⬝ᵥ S.ε k w
  set D : ℕ → P3 → ℝ := fun k w => S.Dv k 0 w + S.Dv k 1 w + S.Dv k 2 w
  -- Integrability.
  have iEn : ∀ k < M.n, IntegrableOn (En k) (M.T k) := fun k hk => S.int_work hk
  have iτ : ∀ k < M.n, IntegrableOn (τ k) (M.T k) := fun k hk => by
    simp only [τ, dotProduct]
    refine integrable_finsetSum _ fun v _ => ?_
    have := M.int_mul (S.ε_int hk v).1 (M.tau k v)
    refine this.congr_fun (fun w _ => ?_) (M.T_meas k)
    simp only [ε]; ring
  have iDa : ∀ k < M.n, ∀ a < 3, IntegrableOn (S.Dv k a) (M.T k) :=
    fun k hk a ha => S.Dv_int hk ha
  have iD : ∀ k < M.n, IntegrableOn (D k) (M.T k) := fun k hk =>
    ((iDa k hk 0 (by norm_num)).add (iDa k hk 1 (by norm_num))).add (iDa k hk 2 (by norm_num))
  have ife : ∀ k < M.n, IntegrableOn (S.fe k) (M.T k) := fun k hk => by
    have h1 := M.int_cont (continuousOn_finsetSum (Finset.range 3) fun a ha =>
      (Poly3.continuous_ev (M.b k a)).continuousOn.mul (S.e_cont hk (Finset.mem_range.1 ha)))
    have h2 : IntegrableOn (fun w => ∑ i : Fin 6, Poly3.ev (M.l k i) w * S.ε k w i) (M.T k) :=
      integrable_finsetSum _ fun i _ => by
        refine (M.int_mul (S.ε_int hk i).1 (M.l k i)).congr_fun (fun w _ => ?_) (M.T_meas k)
        simp only [ε]; ring
    exact h1.add h2
  have id : ∀ k < M.n, ∀ w, En k w = (W k w - S.fe k w) - D k w + τ k w :=
    fun k hk w => S.ident h hk w
  have iW : ∀ k < M.n, IntegrableOn (W k) (M.T k) := fun k hk => by
    refine ((((iEn k hk).add (iD k hk)).sub (iτ k hk)).add
      (ife k hk)).congr_fun (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.sub_apply, id k hk w]; ring
  -- The divergence terms are the flows through the faces.
  have hD : ∑ k ∈ Finset.range M.n, ∫ w in M.T k, D k w = M.forces S.e := by
    rw [← S.faces_sum h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have F := M.facts h hk
    have h01 : IntegrableOn (fun w => S.Dv k 0 w + S.Dv k 1 w) (M.T k) :=
      (iDa k hk 0 (by norm_num)).add (iDa k hk 1 (by norm_num))
    simp only [D]
    rw [integral_add h01 (iDa k hk 2 (by norm_num)),
      integral_add (iDa k hk 0 (by norm_num)) (iDa k hk 1 (by norm_num)),
      S.div_k hk (by norm_num) F, S.div_k hk (by norm_num) F, S.div_k hk (by norm_num) F]
    simp [Finset.sum_range_succ]
  have hWf : ∑ k ∈ Finset.range M.n, ((∫ w in M.T k, W k w) - ∫ w in M.T k, S.fe k w) =
      M.forces S.e := by
    rw [Finset.sum_sub_distrib, S.weak_e h]
    exact add_sub_cancel_left (_ : ℝ) _
  -- The energy is the sum of the integrals of `τ`.
  have hE : S.energy = ∑ k ∈ Finset.range M.n, ∫ w in M.T k, τ k w := by
    have : ∀ k ∈ Finset.range M.n, ∫ w in M.T k, En k w =
        ((∫ w in M.T k, W k w) - ∫ w in M.T k, S.fe k w) -
          (∫ w in M.T k, D k w) + ∫ w in M.T k, τ k w := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h0 : IntegrableOn (fun w => W k w - S.fe k w) (M.T k) := (iW k hk).sub (ife k hk)
      have h1 : IntegrableOn (fun w => W k w - S.fe k w - D k w) (M.T k) := h0.sub (iD k hk)
      calc ∫ w in M.T k, En k w = ∫ w in M.T k, ((W k w - S.fe k w - D k w) + τ k w) :=
            setIntegral_congr_fun (M.T_meas k) fun w _ => id k hk w
        _ = (∫ w in M.T k, (W k w - S.fe k w - D k w)) + ∫ w in M.T k, τ k w :=
            integral_add h1 (iτ k hk)
        _ = ((∫ w in M.T k, (W k w - S.fe k w)) - ∫ w in M.T k, D k w) +
              ∫ w in M.T k, τ k w := by
            rw [integral_sub h0 (iD k hk)]
        _ = _ := by rw [integral_sub (iW k hk) (ife k hk)]
    rw [energy, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hWf,
      hD]
    ring
  -- Each `τ` is at most half of the density of the bound plus half of the energy density.
  have hτ : ∀ k < M.n, ∫ w in M.T k, τ k w ≤
      (∫ w in M.T k, M.qd k w) / 2 + (∫ w in M.T k, En k w) / 2 := by
    intro k hk
    rw [← integral_div, ← integral_div,
      ← integral_add ((M.qd_int k).div_const 2) ((iEn k hk).div_const 2)]
    exact setIntegral_mono (iτ k hk) (((M.qd_int k).div_const 2).add ((iEn k hk).div_const 2))
      fun w => S.tau_le h hk w
  -- The bound, computed with fractions.
  have hη : (M.eta2 : ℝ) = ∑ k ∈ Finset.range M.n, ∫ w in M.T k, M.qd k w := by
    rw [Mesh.eta2, Rat.cast_sum]
    exact Finset.sum_congr rfl fun k hk => M.share_eq (M.facts h (Finset.mem_range.1 hk))
  have hsum := Finset.sum_le_sum fun k hk => hτ k (Finset.mem_range.1 hk)
  rw [← hE, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hη] at hsum
  have : S.energy = ∑ k ∈ Finset.range M.n, ∫ w in M.T k, En k w := rfl
  rw [← this] at hsum
  linarith

end Sol

end ElasTet

end Englib
