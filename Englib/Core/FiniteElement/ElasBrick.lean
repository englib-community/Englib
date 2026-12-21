/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasBrick.Defs
public import Englib.Core.FiniteElement.DivBox
public import Englib.Core.FiniteElement.Tri
public import Englib.Core.Poly.Three
public import Englib.Core.MatQ
public import Englib.Core.QuadForm

/-!
# A proved bound on the error of 3D linear elasticity on bricks (constitutive relation error)

The model: a solid made of bricks (boxes with sides along the axes), with small displacements
and a linear elastic material in each brick (stress `σ = C ε`, `C` any symmetric positive
definite 6 × 6 matrix in Voigt's notation, so isotropic and anisotropic materials alike). It
carries a load `b` per unit of volume, a polynomial in each brick. On each face on the boundary
of the solid, each part of the displacement (along `x`, `y`, `z`) is either fixed (`u = g`
there, `g` a polynomial) or loaded by a traction given as a polynomial; a free face has every
traction 0, a roller has one part fixed.

A solver gives a displacement `u_h`, a polynomial in each brick, and a *balanced stress* `σ̂`,
six polynomials in each brick. The checker verifies, exactly with fractions:
* each brick has positive sides; the compliance `S` satisfies `S C = I` and `S = L D Lᵀ` with
  every pivot `D ≥ 0` (so `S`, hence `C`, is positive definite);
* balance: `div σ̂ + b = 0` in each brick;
* on a face shared by two bricks: it is the same rectangle seen from both, `u_h` is the same on
  both sides, and so is the traction `σ̂ n`;
* on a face on the boundary, part by part: `u_h = g` where fixed, the traction `σ̂ n` equals the
  load where loaded.

Then, for the true displacement `u`, whatever it is, the energy of the error
`Σ ∫ ε(u − u_h) · C ε(u − u_h)` is at most `η² = Σ ∫ (σ̂ − C ε(u_h)) · S (σ̂ − C ε(u_h))`, a
fraction computed exactly (`Sol.energy_le`): the constitutive relation error, the vector form of
the bound of Prager and Synge.

What "the true displacement" means here (`Sol`): each part is continuous on each closed brick,
has a derivative inside each brick that is continuous there and whose parts have finite integral
and finite energy, `u = g` where fixed, and the model holds in the usual weak sense (`Sol.weak`,
the principle of virtual work). The strains may blow up near the edges and corners of the bricks,
as they do along a re-entrant edge.

What is not checked here: that the bricks do not overlap (a grid of bricks, as the checker
builds them, does not); that the model fits a real body. Small displacements and a linear
material are simplifications: this says nothing about the strength or the safety of a real part.

## Main definitions

* `ElasBrick.Mesh`: the data; `Mesh.ok`: the exact checks; `Mesh.eta2`: the bound.
* `ElasBrick.Sol`: a true displacement of the model on the bricks.

## Main statements

* `ElasBrick.Sol.energy_le`: **the energy of the error is at most `eta2`**.

## Summary

- Contents: error bounds for 3D linear elasticity on bricks
- Results: **the energy of the error is at most a number the checker computes exactly**,
  whatever the true displacement; its strains may blow up near edges and corners

## Field

400507 (Structural engineering).

## Tags

finite elements, elasticity, error bound, a posteriori, constitutive relation error,
Prager–Synge, bricks
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap Matrix

namespace Englib

namespace ElasBrick

open Poly3

/-! ### The bound -/

namespace Mesh

variable (M : Mesh)

theorem okPar_eq : M.okPar = M.ok := Par.all_eq _ _

/-- **The bound** `η² = Σ ∫ (σ̂ − C ε(u_h)) · S (σ̂ − C ε(u_h))` over the bricks, computed with
fractions. -/
def eta2 : ℚ := ∑ k ∈ Finset.range M.n, M.share k

/-- **The bound as the checker computes it**: `eta2` with each brick's share rounded up by
`upBits` before the sum (short fractions); at least `eta2` (`eta2_le_eta2Up`). -/
def eta2Up : ℚ := ∑ k ∈ Finset.range M.n, HyperTri.Mesh.upBits (M.share k)

theorem eta2_le_eta2Up : M.eta2 ≤ M.eta2Up :=
  Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _

theorem eta2Par_eq : M.eta2Par = M.eta2Up := Par.sum_range _ _

end Mesh

/-! ### Points, faces and bricks, for real numbers -/

/-- The unit vector along axis `a` (`z` for `a ≥ 2`). -/
def ua (a : ℕ) : ℝ × ℝ × ℝ := if a = 0 then Div3.ux else if a = 1 then Div3.uy else Div3.uz

lemma ua0 : ua 0 = Div3.ux := rfl

lemma ua1 : ua 1 = Div3.uy := rfl

lemma ua2 : ua 2 = Div3.uz := rfl

/-- The point on the plane where coordinate `a` is `x`, with the other two coordinates `v` (in
order). -/
def pt (a : ℕ) (x : ℝ) (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if a = 0 then (x, v) else if a = 1 then (v.1, (x, v.2)) else (v.1, (v.2, x))

/-- `onPlane` is the polynomial on the plane. -/
lemma ev_onPlane (a : ℕ) (p : List (List (List ℚ))) (x : ℚ) (v : ℝ × ℝ) :
    Poly2.ev (onPlane a p x) v = ev p (pt a x v) := by
  unfold onPlane pt
  split_ifs
  · exact ev_atX p x v
  · exact ev_atY p x v.1 v.2
  · exact ev_atZ p x v.1 v.2

/-- Two polynomials that are the `same` take the same values. -/
lemma ev_same {p q : List (List ℚ)} (h : same p q = true) (v : ℝ × ℝ) :
    Poly2.ev p v = Poly2.ev q v := by
  have := Poly2.ev_eq_zero_of_isZero _ h v
  rw [Poly2.ev_add, Poly2.ev_smul] at this
  push_cast at this
  linarith

/-- The sign of the outer normal of face `f`, as a real number. -/
lemma sg_cast (f : ℕ) : ((Mesh.sg f : ℚ) : ℝ) = if f % 2 = 1 then 1 else -1 := by
  unfold Mesh.sg; split_ifs <;> simp

namespace Mesh

variable (M : Mesh)

/-- Brick `k`, closed. -/
def B (k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  Div3.box (M.lo k 0) (M.hi k 0) (M.lo k 1) (M.hi k 1) (M.lo k 2) (M.hi k 2)

/-- The inside of brick `k`. -/
def BO (k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  Div3.ibox (M.lo k 0) (M.hi k 0) (M.lo k 1) (M.hi k 1) (M.lo k 2) (M.hi k 2)

/-- The rectangle of the faces of brick `k` across axis `a`, in the other two coordinates. -/
def R (k a : ℕ) : Set (ℝ × ℝ) :=
  if a = 0 then Icc ((M.lo k 1 : ℝ), (M.lo k 2 : ℝ)) ((M.hi k 1 : ℝ), (M.hi k 2 : ℝ))
  else if a = 1 then Icc ((M.lo k 0 : ℝ), (M.lo k 2 : ℝ)) ((M.hi k 0 : ℝ), (M.hi k 2 : ℝ))
  else Icc ((M.lo k 0 : ℝ), (M.lo k 1 : ℝ)) ((M.hi k 0 : ℝ), (M.hi k 1 : ℝ))

/-- The integral of `F` over face `f` of brick `k`. -/
noncomputable def fint (k f : ℕ) (F : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  ∫ v in M.R k (f / 2), F (pt (f / 2) (M.pl k f) v)

/-- What `ok` says about face `f` of brick `k`, for real numbers. -/
structure FaceFacts (k f : ℕ) : Prop where
  kind_le : M.kind k f ≤ 1
  nbr_lt : M.kind k f = 0 → (M.nbr k f).1 < M.n ∧ (M.nbr k f).2 < 6
  nbr_nbr : M.kind k f = 0 → M.nbr (M.nbr k f).1 (M.nbr k f).2 = (k, f)
  nbr_kind : M.kind k f = 0 → M.kind (M.nbr k f).1 (M.nbr k f).2 = 0
  nbr_ax : M.kind k f = 0 → (M.nbr k f).2 / 2 = f / 2
  nbr_side : M.kind k f = 0 → (M.nbr k f).2 % 2 ≠ f % 2
  nbr_pl : M.kind k f = 0 → M.pl (M.nbr k f).1 (M.nbr k f).2 = M.pl k f
  nbr_lo : M.kind k f = 0 → ∀ c < 3, c ≠ f / 2 → M.lo (M.nbr k f).1 c = M.lo k c
  nbr_hi : M.kind k f = 0 → ∀ c < 3, c ≠ f / 2 → M.hi (M.nbr k f).1 c = M.hi k c
  nbr_u : M.kind k f = 0 → ∀ r < 3, ∀ v,
    ev (M.u k r) (pt (f / 2) (M.pl k f) v) = ev (M.u (M.nbr k f).1 r) (pt (f / 2) (M.pl k f) v)
  nbr_s : M.kind k f = 0 → ∀ r < 3, ∀ v,
    ev (M.s k (vi r (f / 2))) (pt (f / 2) (M.pl k f) v) =
      ev (M.s (M.nbr k f).1 (vi r (f / 2))) (pt (f / 2) (M.pl k f) v)
  fixed : M.kind k f = 1 → ∀ r < 3, M.fix k f r = true → ∀ v,
    ev (M.u k r) (pt (f / 2) (M.pl k f) v) = ev (M.g r) (pt (f / 2) (M.pl k f) v)
  loaded : M.kind k f = 1 → ∀ r < 3, M.fix k f r = false → ∀ v,
    (sg f : ℝ) * ev (M.s k (vi r (f / 2))) (pt (f / 2) (M.pl k f) v) =
      ev (M.t k f r) (pt (f / 2) (M.pl k f) v)

/-- What `ok` says about brick `k`, for real numbers. -/
structure BrickFacts (k : ℕ) : Prop where
  lt : ∀ a < 3, M.lo k a < M.hi k a
  mat : M.matOk k = true
  bal : ∀ r < 3, ∀ w, ev (dx (M.s k (vi r 0))) w + ev (dy (M.s k (vi r 1))) w +
    ev (dz (M.s k (vi r 2))) w + ev (M.b k r) w = 0
  face : ∀ f < 6, M.FaceFacts k f

lemma faceFacts {k f : ℕ} (h : M.faceOk k f = true) : M.FaceFacts k f := by
  unfold faceOk at h
  by_cases h0 : M.kind k f = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨hlt, hlt'⟩, hnn⟩, hkind⟩, hsame⟩, hrows⟩ := h
    simp only [sameFace, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, beq_iff_eq] at hsame
    obtain ⟨⟨⟨hax, hside⟩, hpl⟩, hrect⟩ := hsame
    refine ⟨by omega, fun _ => ⟨hlt, hlt'⟩, fun _ => hnn, fun _ => hkind, fun _ => hax,
      fun _ => hside, fun _ => hpl.symm, fun _ c hc hne => ?_, fun _ c hc hne => ?_,
      fun _ r hr v => ?_, fun _ r hr v => ?_, fun h1 => by omega, fun h1 => by omega⟩
    · rcases hrect c hc with h | h
      · exact absurd h hne
      · exact h.1.symm
    · rcases hrect c hc with h | h
      · exact absurd h hne
      · exact h.2.symm
    · have := ev_same (hrows r hr).1 v
      rwa [ev_onPlane, ev_onPlane] at this
    · have := ev_same (hrows r hr).2 v
      rwa [ev_onPlane, ev_onPlane] at this
  · rw [ite_eq_right h0] at h
    by_cases h1 : M.kind k f = 1
    · rw [ite_eq_left h1] at h
      simp only [List.all_eq_true, List.mem_range] at h
      refine ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun _ r hr hf v => ?_, fun _ r hr hf v => ?_⟩
      · have h' := h r hr
        rw [ite_eq_left hf] at h'
        have := ev_same h' v
        rwa [ev_onPlane, ev_onPlane] at this
      · have h' := h r hr
        rw [ite_eq_right (by simp [hf])] at h'
        have := ev_same h' v
        rwa [ev_onPlane, ev_onPlane, ev_smul] at this
    · rw [ite_eq_right h1] at h
      exact absurd h (by simp)

lemma brickFacts {k : ℕ} (h : M.brickOk k = true) : M.BrickFacts k := by
  unfold brickOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlt, hmat⟩, hbal⟩, hface⟩ := h
  refine ⟨hlt, hmat, fun r hr w => ?_, fun f hf => M.faceFacts (hface f hf)⟩
  have := ev_eq_zero_of_isZero _ (hbal r hr) w
  simpa only [bal, ev_add] using this

lemma facts (h : M.ok = true) {k : ℕ} (hk : k < M.n) : M.BrickFacts k := by
  unfold ok at h
  simp only [List.all_eq_true, List.mem_range] at h
  exact M.brickFacts (h k hk)

end Mesh

/-! ### Linear algebra: the work of a stress mismatch is at most half the bound plus half the
energy -/

/-- **The pointwise inequality of the bound.** With `C` the stiffness and `S` a symmetric
positive semidefinite matrix such that `S C = I`, a stress mismatch `τ` and a strain `ε`:
`τ · ε ≤ (τ · S τ) / 2 + (ε · C ε) / 2`. -/
lemma work_le {S C : Matrix (Fin 6) (Fin 6) ℝ} (hSC : S * C = 1) (hT : Sᵀ = S)
    (hS : ∀ x, 0 ≤ quadForm S x) (τ ε : Fin 6 → ℝ) :
    τ ⬝ᵥ ε ≤ quadForm S τ / 2 + ε ⬝ᵥ (C *ᵥ ε) / 2 := by
  set y := C *ᵥ ε
  have hε : S *ᵥ y = ε := by simp only [y, mulVec_mulVec, hSC, one_mulVec]
  have hε' : y ᵥ* S = ε := by
    rw [← hT, vecMul_transpose, hε]
  have h1 := hS (τ - y)
  have e1 : quadForm S (τ - y) = quadForm S τ - 2 * (τ ⬝ᵥ ε) + ε ⬝ᵥ y := by
    simp only [quadForm, mulVec_sub, sub_dotProduct, dotProduct_sub, hε]
    rw [dotProduct_mulVec y S τ, hε', dotProduct_comm ε τ, dotProduct_comm y ε]
    ring
  rw [e1] at h1
  linarith

/-! ### The material, the bricks and integrals -/

namespace Mesh

variable (M : Mesh)

/-- The stiffness of brick `k`, a real matrix. -/
noncomputable def Cr (k : ℕ) : Matrix (Fin 6) (Fin 6) ℝ := (MatQ.asMat (M.C k)).map Rat.cast

/-- The compliance of brick `k`, a real matrix. -/
noncomputable def Sr (k : ℕ) : Matrix (Fin 6) (Fin 6) ℝ := (MatQ.asMat (M.S k)).map Rat.cast

/-- What `matOk` says, for real matrices: `S C = I`, `S` symmetric and positive semidefinite. -/
lemma mat_real {k : ℕ} (h : M.matOk k = true) :
    M.Sr k * M.Cr k = 1 ∧ (M.Sr k)ᵀ = M.Sr k ∧ ∀ x, 0 ≤ quadForm (M.Sr k) x := by
  unfold matOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [MatQ.same_iff, MatQ.mul_eq, MatQ.one_eq] at h1
  have h1' : MatQ.asMat (M.S k) * MatQ.asMat (M.C k) = 1 := h1
  have p := (MatQ.psdCert_iff.1 h2).map_rat (K := ℝ)
  refine ⟨?_, p.transpose_eq, p.nonneg⟩
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h1'
  simpa [Sr, Cr, RingHom.map_mul] using this

lemma B_eq (k : ℕ) : M.B k = Icc ((M.lo k 0 : ℝ), ((M.lo k 1 : ℝ), (M.lo k 2 : ℝ)))
    ((M.hi k 0 : ℝ), ((M.hi k 1 : ℝ), (M.hi k 2 : ℝ))) := rfl

lemma B_meas (k : ℕ) : MeasurableSet (M.B k) := measurableSet_Icc

lemma B_compact (k : ℕ) : IsCompact (M.B k) := isCompact_Icc

lemma int_cont {k : ℕ} {h : ℝ × ℝ × ℝ → ℝ} (hh : ContinuousOn h (M.B k)) :
    IntegrableOn h (M.B k) :=
  hh.integrableOn_compact (M.B_compact k)

lemma int_mul {k : ℕ} {h : ℝ × ℝ × ℝ → ℝ} (hh : IntegrableOn h (M.B k))
    (p : List (List (List ℚ))) : IntegrableOn (fun w => h w * ev p w) (M.B k) :=
  hh.mul_continuousOn (continuous_ev p).continuousOn (M.B_compact k)

lemma int_poly (k : ℕ) (p : List (List (List ℚ))) : IntegrableOn (fun w => ev p w) (M.B k) :=
  M.int_cont (continuous_ev p).continuousOn

/-- Two functions of finite integral and finite energy: their product has a finite integral
(`|f g| ≤ f² + g²`). -/
lemma int_mul2 {k : ℕ} {f g : ℝ × ℝ × ℝ → ℝ} (hf : IntegrableOn f (M.B k))
    (hg : IntegrableOn g (M.B k)) (hf2 : IntegrableOn (fun z => f z ^ 2) (M.B k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.B k)) :
    IntegrableOn (fun z => f z * g z) (M.B k) := by
  refine Integrable.mono' (hf2.add hg2) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := sq_nonneg (|f z| - |g z|)
  have h2 := sq_abs (f z)
  have h3 := sq_abs (g z)
  simp only [Pi.add_apply]
  nlinarith

/-- A sum of two functions of finite energy has finite energy (`(f + g)² ≤ 2 f² + 2 g²`). -/
lemma int_sq_add {k : ℕ} {f g : ℝ × ℝ × ℝ → ℝ} (hf : IntegrableOn f (M.B k))
    (hg : IntegrableOn g (M.B k)) (hf2 : IntegrableOn (fun z => f z ^ 2) (M.B k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.B k)) :
    IntegrableOn (fun z => (f z + g z) ^ 2) (M.B k) := by
  have h := (hf2.add hg2).add ((M.int_mul2 hf hg hf2 hg2).const_mul 2)
  refine h.congr_fun (fun z _ => ?_) (M.B_meas k)
  simp only [Pi.add_apply]; ring

/-- A function of finite integral and finite energy minus a polynomial: finite energy. -/
lemma sq_sub {k : ℕ} {g : ℝ × ℝ × ℝ → ℝ} (hg : IntegrableOn g (M.B k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.B k)) (p : List (List (List ℚ))) :
    IntegrableOn (fun z => (g z - ev p z) ^ 2) (M.B k) := by
  have h := M.int_sq_add hg ((M.int_poly k p).neg) hg2
    (by simpa only [Pi.neg_apply, neg_sq] using
      M.int_cont (k := k) (h := fun z => ev p z ^ 2) ((continuous_ev p).pow 2).continuousOn)
  refine h.congr_fun (fun z _ => ?_) (M.B_meas k)
  simp only [Pi.neg_apply, sub_eq_add_neg]

/-- The work of the loads on face `f` of brick `k` for a displacement with parts `w r`: on a
face on the boundary, the integral over the face of the traction times the displacement, for
each part that is not fixed; 0 on a shared face. -/
noncomputable def bd (k f : ℕ) (w : ℕ → ℝ × ℝ × ℝ → ℝ) : ℝ :=
  if M.kind k f = 1 then
    ∑ r ∈ Finset.range 3, (if M.fix k f r then 0 else M.fint k f fun p => ev (M.t k f r) p * w r p)
  else 0

end Mesh

/-! ### The true displacement -/

/-- The strain (Voigt's notation) of a displacement whose parts have the derivatives `d r`, part
`v`: `∂u_x/∂x`, `∂u_y/∂y`, `∂u_z/∂z`, `∂u_y/∂z + ∂u_z/∂y`, `∂u_x/∂z + ∂u_z/∂x`,
`∂u_x/∂y + ∂u_y/∂x`. -/
noncomputable def strain (d : ℕ → ℝ × ℝ × ℝ →L[ℝ] ℝ) (v : ℕ) : ℝ :=
  if v = 0 then d 0 (ua 0) else if v = 1 then d 1 (ua 1) else if v = 2 then d 2 (ua 2)
  else if v = 3 then d 1 (ua 2) + d 2 (ua 1) else if v = 4 then d 0 (ua 2) + d 2 (ua 0)
  else d 0 (ua 1) + d 1 (ua 0)

/-- The work `η · C ε` of the stress `C ε` of the strain `ε` on the strain `η`. -/
noncomputable def work (C : Fin 6 → Fin 6 → ℚ) (ε η : Fin 6 → ℝ) : ℝ :=
  η ⬝ᵥ ((MatQ.asMat C).map Rat.cast *ᵥ ε)

/-- Test displacements for the weak form: three parts `v k r` (`r < 3`) on each brick `k`,
continuous on the closed brick, with derivatives `v' k r` inside, continuous there, whose parts
have finite integral and finite energy, the same values on both sides of a shared face, and `0`
where the displacement is fixed. -/
structure Adm (M : Mesh) (v : ℕ → ℕ → ℝ × ℝ × ℝ → ℝ)
    (v' : ℕ → ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ) : Prop where
  cont : ∀ k < M.n, ∀ r < 3, ContinuousOn (v k r) (M.B k)
  diff : ∀ k < M.n, ∀ r < 3, ∀ w ∈ M.BO k, HasFDerivAt (v k r) (v' k r w) w
  dcont : ∀ k < M.n, ∀ r < 3, ContinuousOn (v' k r) (M.BO k)
  i1 : ∀ k < M.n, ∀ r < 3, ∀ a < 3, IntegrableOn (fun w => v' k r w (ua a)) (M.B k)
  i2 : ∀ k < M.n, ∀ r < 3, ∀ a < 3, IntegrableOn (fun w => v' k r w (ua a) ^ 2) (M.B k)
  shared : ∀ k < M.n, ∀ f < 6, M.kind k f = 0 → ∀ r < 3, ∀ x ∈ M.R k (f / 2),
    v k r (pt (f / 2) (M.pl k f) x) = v (M.nbr k f).1 r (pt (f / 2) (M.pl k f) x)
  fixed : ∀ k < M.n, ∀ f < 6, M.kind k f = 1 → ∀ r < 3, M.fix k f r = true →
    ∀ x ∈ M.R k (f / 2), v k r (pt (f / 2) (M.pl k f) x) = 0

/-- A true displacement of the model on the bricks: parts `u r` (along axis `r`), with
derivatives `u' r`.
* each part is continuous on each closed brick and has a derivative inside each brick,
  continuous there (it may have a kink where two bricks meet, and its strains may blow up near
  the edges and corners of the bricks);
* the parts of the derivatives have finite integral and finite energy on each brick;
* `u = g` where the displacement is fixed;
* `weak`: the model holds in the weak sense (the principle of virtual work): for every test
  displacement `v`, `Σ ∫ ε(v) · C ε(u) = Σ ∫ b · v + (the work of the loads on the boundary)`. -/
structure Sol (M : Mesh) where
  /-- The true displacement, part along axis `r`. -/
  u : ℕ → ℝ × ℝ × ℝ → ℝ
  /-- The derivative of `u r`, inside the bricks. -/
  u' : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ
  cont : ∀ k < M.n, ∀ r < 3, ContinuousOn (u r) (M.B k)
  diff : ∀ k < M.n, ∀ r < 3, ∀ w ∈ M.BO k, HasFDerivAt (u r) (u' r w) w
  dcont : ∀ k < M.n, ∀ r < 3, ContinuousOn (u' r) (M.BO k)
  i1 : ∀ k < M.n, ∀ r < 3, ∀ a < 3, IntegrableOn (fun w => u' r w (ua a)) (M.B k)
  i2 : ∀ k < M.n, ∀ r < 3, ∀ a < 3, IntegrableOn (fun w => u' r w (ua a) ^ 2) (M.B k)
  fixed : ∀ k < M.n, ∀ f < 6, M.kind k f = 1 → ∀ r < 3, M.fix k f r = true →
    ∀ x ∈ M.R k (f / 2), u r (pt (f / 2) (M.pl k f) x) = ev (M.g r) (pt (f / 2) (M.pl k f) x)
  weak : ∀ v v', Adm M v v' →
    ∑ k ∈ Finset.range M.n, ∫ w in M.B k,
        work (M.C k) (fun i => strain (fun r => u' r w) i) (fun i => strain (fun r => v' k r w) i) =
      (∑ k ∈ Finset.range M.n, ∫ w in M.B k, ∑ r ∈ Finset.range 3, ev (M.b k r) w * v k r w) +
        ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, M.bd k f (v k)

/-! ### Derivatives of polynomials, faces and the divergence theorem on one brick -/

/-- The derivative of a polynomial, as a linear map. -/
noncomputable def dP (p : List (List (List ℚ))) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ev (dx p) w • ex + ev (dy p) w • ey + ev (dz p) w • ez

lemma hasFDerivAt_dP (p : List (List (List ℚ))) (w : ℝ × ℝ × ℝ) :
    HasFDerivAt (ev p) (dP p w) w :=
  hasFDerivAt_ev p w

lemma cont_dP (p : List (List (List ℚ))) (s : Set (ℝ × ℝ × ℝ)) : ContinuousOn (dP p) s :=
  (((continuous_ev _).continuousOn.smul continuousOn_const).add
    ((continuous_ev _).continuousOn.smul continuousOn_const)).add
    ((continuous_ev _).continuousOn.smul continuousOn_const)

/-- The part along axis `a` of the derivative of a polynomial. -/
lemma dP_ua (p : List (List (List ℚ))) (w : ℝ × ℝ × ℝ) (a : ℕ) :
    dP p w (ua a) = ev (Mesh.dAx a p) w := by
  unfold dP ua Mesh.dAx
  split_ifs <;> simp [Div3.ux, Div3.uy, Div3.uz]

namespace Mesh

variable (M : Mesh)

lemma BO_sub {k : ℕ} : M.BO k ⊆ M.B k := fun _ hw =>
  ⟨⟨hw.1.1.le, hw.2.1.1.le, hw.2.2.1.le⟩, ⟨hw.1.2.le, hw.2.1.2.le, hw.2.2.2.le⟩⟩

/-- A point of a face of brick `k` is in the brick. -/
lemma pt_mem {k f : ℕ} (hf : f < 6) (hlt : ∀ a < 3, M.lo k a < M.hi k a) {v : ℝ × ℝ}
    (hv : v ∈ M.R k (f / 2)) : pt (f / 2) (M.pl k f) v ∈ M.B k := by
  have l0 : (M.lo k 0 : ℝ) ≤ M.hi k 0 := by exact_mod_cast (hlt 0 (by norm_num)).le
  have l1 : (M.lo k 1 : ℝ) ≤ M.hi k 1 := by exact_mod_cast (hlt 1 (by norm_num)).le
  have l2 : (M.lo k 2 : ℝ) ≤ M.hi k 2 := by exact_mod_cast (hlt 2 (by norm_num)).le
  rw [B_eq]
  interval_cases f <;>
    simp_all [R, pl, pt, Prod.le_def, mem_Icc]

/-- The rectangle of a face is compact. -/
lemma R_compact (k a : ℕ) : IsCompact (M.R k a) := by
  unfold R; split_ifs <;> exact isCompact_Icc

/-- A function continuous on the closed brick has a finite integral on each face. -/
lemma face_int {k f : ℕ} (hf : f < 6) (hlt : ∀ a < 3, M.lo k a < M.hi k a)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : ContinuousOn F (M.B k)) :
    IntegrableOn (fun v => F (pt (f / 2) (M.pl k f) v)) (M.R k (f / 2)) := by
  refine ContinuousOn.integrableOn_compact (M.R_compact k _) ?_
  refine hF.comp ?_ fun v hv => M.pt_mem hf hlt hv
  unfold pt
  split_ifs <;> fun_prop

/-- **The divergence theorem on brick `k`**, for a field `(F 0, F 1, F 2)` continuous on the
closed brick, with a derivative inside that is continuous there and whose divergence has a finite
integral: the integral of the divergence is the flow out through the six faces. -/
lemma div_brick {k : ℕ} (hlt : ∀ a < 3, M.lo k a < M.hi k a) (F : ℕ → ℝ × ℝ × ℝ → ℝ)
    (F' : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ) (hc : ∀ a < 3, ContinuousOn (F a) (M.B k))
    (hd : ∀ a < 3, ∀ w ∈ M.BO k, HasFDerivAt (F a) (F' a w) w)
    (hdc : ∀ a < 3, ContinuousOn (F' a) (M.BO k))
    (hi : IntegrableOn (fun w => F' 0 w (ua 0) + F' 1 w (ua 1) + F' 2 w (ua 2)) (M.B k)) :
    ∫ w in M.B k, (F' 0 w (ua 0) + F' 1 w (ua 1) + F' 2 w (ua 2)) =
      ∑ f ∈ Finset.range 6, (sg f : ℝ) * M.fint k f (F (f / 2)) := by
  have l0 : (M.lo k 0 : ℝ) < M.hi k 0 := by exact_mod_cast hlt 0 (by norm_num)
  have l1 : (M.lo k 1 : ℝ) < M.hi k 1 := by exact_mod_cast hlt 1 (by norm_num)
  have l2 : (M.lo k 2 : ℝ) < M.hi k 2 := by exact_mod_cast hlt 2 (by norm_num)
  have hi' : IntegrableOn (fun w => F' 0 w Div3.ux + F' 1 w Div3.uy + F' 2 w Div3.uz)
      (Div3.box (M.lo k 0) (M.hi k 0) (M.lo k 1) (M.hi k 1) (M.lo k 2) (M.hi k 2)) := hi
  -- Bounds on the faces, from continuity on the compact brick.
  have bound : ∀ a < 3, ∃ C : ℝ, ∀ w ∈ M.B k, |F a w| ≤ C := fun a ha => by
    obtain ⟨C, hC⟩ := (M.B_compact k).exists_bound_of_continuousOn (hc a ha)
    exact ⟨C, fun w hw => by simpa [Real.norm_eq_abs] using hC w hw⟩
  obtain ⟨C0, h0⟩ := bound 0 (by norm_num)
  obtain ⟨C1, h1⟩ := bound 1 (by norm_num)
  obtain ⟨C2, h2⟩ := bound 2 (by norm_num)
  have h := Div3.integral_divergence_box_edges l0 l1 l2 (F 0) (F 1) (F 2) (F' 0) (F' 1) (F' 2)
    ((hc 0 (by norm_num)).mono sdiff_subset) ((hc 1 (by norm_num)).mono sdiff_subset)
    ((hc 2 (by norm_num)).mono sdiff_subset) (hd 0 (by norm_num)) (hd 1 (by norm_num))
    (hd 2 (by norm_num)) (hdc 0 (by norm_num)) (hdc 1 (by norm_num)) (hdc 2 (by norm_num))
    hi'
    (fun _ => C0) (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (fun x hx v hv => h0 _ (Div3.mem_x hx hv).1)
    (fun _ => C1) (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (fun y hy p hp => h1 _ (Div3.mem_y hy hp).1)
    (fun _ => C2) (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (fun z hz p hp => h2 _ (Div3.mem_z hz hp).1)
  have fi : ∀ f < 6, IntegrableOn (fun v => F (f / 2) (pt (f / 2) (M.pl k f) v)) (M.R k (f / 2)) :=
    fun f hf => M.face_int hf hlt (hc _ (by omega))
  have i0 := fi 0 (by norm_num)
  have i1 := fi 1 (by norm_num)
  have i2 := fi 2 (by norm_num)
  have i3 := fi 3 (by norm_num)
  have i4 := fi 4 (by norm_num)
  have i5 := fi 5 (by norm_num)
  norm_num [R, pl, pt] at i0 i1 i2 i3 i4 i5
  simp only [ua0, ua1, ua2]
  change ∫ w in Div3.box (M.lo k 0) (M.hi k 0) (M.lo k 1) (M.hi k 1) (M.lo k 2) (M.hi k 2),
    (F' 0 w Div3.ux + F' 1 w Div3.uy + F' 2 w Div3.uz) = _
  rw [h, integral_sub i1 i0, integral_sub i3 i2, integral_sub i5 i4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, fint, R, pl, pt, sg, Nat.reduceDiv,
    Nat.reduceMod]
  norm_num
  ring

end Mesh

/-! ### The error -/

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- The error `u − u_h` in brick `k`, part along axis `r`. -/
noncomputable def e (k r : ℕ) (w : ℝ × ℝ × ℝ) : ℝ := S.u r w - ev (M.u k r) w

/-- The derivative of the error, part along axis `r`. -/
noncomputable def d (k r : ℕ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ := S.u' r w - dP (M.u k r) w

/-- The strain of the error in brick `k`. -/
noncomputable def ε (k : ℕ) (w : ℝ × ℝ × ℝ) : Fin 6 → ℝ := fun i => strain (fun r => S.d k r w) i

/-- **The energy of the error**: `Σ ∫ ε(u − u_h) · C ε(u − u_h)` over the bricks. -/
noncomputable def energy : ℝ :=
  ∑ k ∈ Finset.range M.n, ∫ w in M.B k, work (M.C k) (S.ε k w) (S.ε k w)

lemma d_ua (k r : ℕ) (w : ℝ × ℝ × ℝ) (a : ℕ) :
    S.d k r w (ua a) = S.u' r w (ua a) - ev (Mesh.dAx a (M.u k r)) w := by
  simp only [d, sub_apply, dP_ua]

variable {k r : ℕ}

lemma e_cont (hk : k < M.n) (hr : r < 3) : ContinuousOn (S.e k r) (M.B k) :=
  (S.cont k hk r hr).sub (continuous_ev _).continuousOn

lemma e_diff (hk : k < M.n) (hr : r < 3) {w : ℝ × ℝ × ℝ} (hw : w ∈ M.BO k) :
    HasFDerivAt (S.e k r) (S.d k r w) w :=
  (S.diff k hk r hr w hw).sub (hasFDerivAt_ev _ w)

lemma d_cont (hk : k < M.n) (hr : r < 3) : ContinuousOn (S.d k r) (M.BO k) :=
  (S.dcont k hk r hr).sub (cont_dP _ _)

/-- The parts of the derivative of the error: finite integral and finite energy. -/
lemma parts (hk : k < M.n) (hr : r < 3) {a : ℕ} (ha : a < 3) :
    IntegrableOn (fun w => S.d k r w (ua a)) (M.B k) ∧
      IntegrableOn (fun w => S.d k r w (ua a) ^ 2) (M.B k) := by
  simp only [d_ua]
  exact ⟨(S.i1 k hk r hr a ha).sub (M.int_poly k _),
    M.sq_sub (S.i1 k hk r hr a ha) (S.i2 k hk r hr a ha) _⟩

/-- Each part of the strain of the error: finite integral and finite energy. -/
lemma ε_int (hk : k < M.n) (i : ℕ) :
    IntegrableOn (fun w => strain (fun r => S.d k r w) i) (M.B k) ∧
      IntegrableOn (fun w => strain (fun r => S.d k r w) i ^ 2) (M.B k) := by
  have P := fun r (hr : r < 3) a (ha : a < 3) => S.parts hk hr ha
  have sum2 : ∀ r a r' a', r < 3 → a < 3 → r' < 3 → a' < 3 →
      IntegrableOn (fun w => S.d k r w (ua a) + S.d k r' w (ua a')) (M.B k) ∧
      IntegrableOn (fun w => (S.d k r w (ua a) + S.d k r' w (ua a')) ^ 2) (M.B k) :=
    fun r a r' a' hr ha hr' ha' => ⟨(P r hr a ha).1.add (P r' hr' a' ha').1,
      M.int_sq_add (P r hr a ha).1 (P r' hr' a' ha').1 (P r hr a ha).2 (P r' hr' a' ha').2⟩
  unfold strain
  split_ifs
  · exact P 0 (by norm_num) 0 (by norm_num)
  · exact P 1 (by norm_num) 1 (by norm_num)
  · exact P 2 (by norm_num) 2 (by norm_num)
  · exact sum2 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sum2 0 2 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sum2 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The work of a real matrix written out. -/
lemma work_eq (C : Fin 6 → Fin 6 → ℚ) (ε η : Fin 6 → ℝ) :
    work C ε η = ∑ i, ∑ j, η i * ((C i j : ℝ) * ε j) := by
  simp only [work, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]

/-- The energy density of the error has a finite integral on each brick. -/
lemma int_work (hk : k < M.n) :
    IntegrableOn (fun w => work (M.C k) (S.ε k w) (S.ε k w)) (M.B k) := by
  simp only [work_eq]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := (M.int_mul2 (S.ε_int hk i).1 (S.ε_int hk j).1 (S.ε_int hk i).2
    (S.ε_int hk j).2).const_mul (M.C k i j : ℝ)
  refine IntegrableOn.congr_fun h (fun w _ => ?_) (M.B_meas k)
  simp only [ε]; ring

/-- The field `σ̂ᵀ e` across axis `a`: `Σ_r σ̂_ra e_r`. -/
noncomputable def Fe (k a : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  ∑ r ∈ Finset.range 3, ev (M.s k (vi r a)) w * S.e k r w

/-- Its derivative. -/
noncomputable def Fe' (k a : ℕ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ∑ r ∈ Finset.range 3, (ev (M.s k (vi r a)) w • S.d k r w + S.e k r w • dP (M.s k (vi r a)) w)

lemma Fe'_ua (k a : ℕ) (w : ℝ × ℝ × ℝ) (b : ℕ) :
    S.Fe' k a w (ua b) = ∑ r ∈ Finset.range 3, (ev (M.s k (vi r a)) w * S.d k r w (ua b) +
      S.e k r w * ev (Mesh.dAx b (M.s k (vi r a))) w) := by
  simp only [Fe', sum_apply, add_apply, smul_apply, smul_eq_mul, dP_ua]

/-- The flow of the traction of the balanced stress times the error out through face `f`. -/
noncomputable def Sd (k f : ℕ) : ℝ := (Mesh.sg f : ℝ) * M.fint k f (S.Fe k (f / 2))

/-- The divergence of `σ̂ᵀ e` in brick `k`. -/
noncomputable def Dv (k : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  S.Fe' k 0 w (ua 0) + S.Fe' k 1 w (ua 1) + S.Fe' k 2 w (ua 2)

lemma Dv_int (hk : k < M.n) : IntegrableOn (S.Dv k) (M.B k) := by
  have one : ∀ a < 3, IntegrableOn (fun w => S.Fe' k a w (ua a)) (M.B k) := fun a ha => by
    simp only [Fe'_ua]
    refine integrable_finsetSum _ fun r hr => ?_
    have hr := Finset.mem_range.1 hr
    have h1 := M.int_mul (S.parts hk hr ha).1 (M.s k (vi r a))
    have h2 := M.int_cont ((S.e_cont hk hr).mul (continuous_ev
      (Mesh.dAx a (M.s k (vi r a)))).continuousOn)
    refine (h1.add h2).congr_fun (fun w _ => ?_) (M.B_meas k)
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  exact ((one 0 (by norm_num)).add (one 1 (by norm_num))).add (one 2 (by norm_num))

/-- **The divergence theorem for `σ̂ᵀ e` on brick `k`**: the integral of its divergence is the
flow out through the six faces. -/
lemma div_e (h : M.ok = true) (hk : k < M.n) :
    ∫ w in M.B k, S.Dv k w = ∑ f ∈ Finset.range 6, S.Sd k f := by
  have F := M.facts h hk
  refine M.div_brick F.lt (S.Fe k) (S.Fe' k) (fun a _ => ?_) (fun a _ w hw => ?_)
    (fun a _ => ?_) (S.Dv_int hk)
  · exact continuousOn_finsetSum _ fun r hr =>
      (continuous_ev _).continuousOn.mul (S.e_cont hk (Finset.mem_range.1 hr))
  · have := HasFDerivAt.fun_sum (u := Finset.range 3) (A := fun r w =>
      ev (M.s k (vi r a)) w * S.e k r w) (x := w) fun r hr =>
      (hasFDerivAt_ev (M.s k (vi r a)) w).mul (S.e_diff hk (Finset.mem_range.1 hr) hw)
    refine this.congr_fderiv ?_
    simp only [Fe']
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [dP]
  · refine continuousOn_finsetSum _ fun r hr => ?_
    have hr := Finset.mem_range.1 hr
    exact ((continuous_ev _).continuousOn.smul (S.d_cont hk hr)).add
      (((S.e_cont hk hr).mono M.BO_sub).smul (cont_dP _ _))

end Sol

/-! ### The faces: shared faces cancel, faces on the boundary give the work of the loads -/

namespace Mesh

variable (M : Mesh)

lemma R_meas (k a : ℕ) : MeasurableSet (M.R k a) := by
  unfold R; split_ifs <;> exact measurableSet_Icc

/-- The neighbour across a shared face has the same face rectangle. -/
lemma R_nbr {k f : ℕ} (hf : f < 6) (F : M.FaceFacts k f) (h0 : M.kind k f = 0) :
    M.R (M.nbr k f).1 (f / 2) = M.R k (f / 2) := by
  have lo := F.nbr_lo h0
  have hi := F.nbr_hi h0
  have ha : f / 2 < 3 := by omega
  unfold R
  interval_cases hf2 : f / 2
  · simp only [↓reduceIte, lo 1 (by norm_num) (by norm_num), lo 2 (by norm_num) (by norm_num),
      hi 1 (by norm_num) (by norm_num), hi 2 (by norm_num) (by norm_num)]
  · simp only [one_ne_zero, ↓reduceIte, lo 0 (by norm_num) (by norm_num),
      lo 2 (by norm_num) (by norm_num), hi 0 (by norm_num) (by norm_num),
      hi 2 (by norm_num) (by norm_num)]
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      lo 0 (by norm_num) (by norm_num), lo 1 (by norm_num) (by norm_num),
      hi 0 (by norm_num) (by norm_num), hi 1 (by norm_num) (by norm_num)]

/-- Faces on opposite sides have opposite signs. -/
lemma sg_opp {f f' : ℕ} (h : f' % 2 ≠ f % 2) : (sg f' : ℝ) = -(sg f : ℝ) := by
  rw [sg_cast, sg_cast]
  have := Nat.mod_two_eq_zero_or_one f
  have := Nat.mod_two_eq_zero_or_one f'
  split_ifs <;> first | (exfalso; omega) | norm_num

end Mesh

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- On a shared face, the flows of the traction times the error out of the two bricks cancel. -/
lemma Sd_pair (h : M.ok = true) {k f : ℕ} (hk : k < M.n) (hf : f < 6) (h0 : M.kind k f = 0) :
    S.Sd k f + S.Sd (M.nbr k f).1 (M.nbr k f).2 = 0 := by
  have F := (M.facts h hk).face f hf
  have hax := F.nbr_ax h0
  have e : M.fint (M.nbr k f).1 (M.nbr k f).2 (S.Fe (M.nbr k f).1 ((M.nbr k f).2 / 2)) =
      M.fint k f (S.Fe k (f / 2)) := by
    unfold Mesh.fint
    rw [hax, F.nbr_pl h0, M.R_nbr hf F h0]
    refine setIntegral_congr_fun (M.R_meas k _) fun v _ => ?_
    simp only [Sol.Fe, Sol.e]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr := Finset.mem_range.1 hr
    rw [F.nbr_s h0 r hr v, F.nbr_u h0 r hr v]
  simp only [Sd, e, Mesh.sg_opp (F.nbr_side h0)]
  ring

/-- On a face on the boundary, the flow of the traction times the error is the work of the
loads on the error (0 where the displacement is fixed, where the error is 0). -/
lemma Sd_edge (h : M.ok = true) {k f : ℕ} (hk : k < M.n) (hf : f < 6) (h1 : M.kind k f = 1) :
    S.Sd k f = M.bd k f (S.e k) := by
  have BF := M.facts h hk
  have F := BF.face f hf
  have hint : ∀ r ∈ Finset.range 3, IntegrableOn (fun v =>
      ev (M.s k (vi r (f / 2))) (pt (f / 2) (M.pl k f) v) * S.e k r (pt (f / 2) (M.pl k f) v))
      (M.R k (f / 2)) := fun r hr =>
    M.face_int (F := fun w => ev (M.s k (vi r (f / 2))) w * S.e k r w) hf BF.lt
      ((continuous_ev _).continuousOn.mul (S.e_cont hk (Finset.mem_range.1 hr)))
  rw [Sd, Mesh.bd, ite_eq_left h1, Mesh.fint]
  simp only [Sol.Fe]
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr := Finset.mem_range.1 hr
  cases hfix : M.fix k f r
  · rw [ite_eq_right (by simp), Mesh.fint, ← integral_const_mul]
    refine setIntegral_congr_fun (M.R_meas k _) fun v _ => ?_
    rw [← F.loaded h1 r hr hfix v]
    ring
  · rw [ite_eq_left rfl, ← integral_const_mul]
    refine (setIntegral_congr_fun (M.R_meas k _) fun v hv => ?_).trans (integral_zero _ _)
    simp only [Sol.e, S.fixed k hk f hf h1 r hr hfix v hv, F.fixed h1 r hr hfix v, sub_self,
      mul_zero]

/-- **The flows of the traction times the error through all the faces add up to the work of
the loads on the boundary on the error.** -/
lemma faces_eq (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, S.Sd k f =
      ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, M.bd k f (S.e k) := by
  set G : ℕ × ℕ → ℝ := fun x => S.Sd x.1 x.2 - M.bd x.1 x.2 (S.e x.1)
  have e : ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, S.Sd k f -
      ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, M.bd k f (S.e k) =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 6, G x := by
    rw [Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
  have mem : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 6, x.1 < M.n ∧ x.2 < 6 := by
    intro x hx; simpa using hx
  have bd0 : ∀ k f w, M.kind k f = 0 → M.bd k f w = 0 := by
    intro k f w h0; rw [Mesh.bd, ite_eq_right (by omega)]
  have g1 : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 6,
      G x + G (if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x) = 0 := by
    intro x hx
    obtain ⟨hk, hf⟩ := mem x hx
    have F := (M.facts h hk).face x.2 hf
    by_cases h0 : M.kind x.1 x.2 = 0
    · rw [ite_eq_left h0]
      simp only [G, bd0 _ _ _ h0, bd0 _ _ _ (F.nbr_kind h0)]
      linarith [S.Sd_pair h hk hf h0]
    · have h1 : M.kind x.1 x.2 = 1 := by have := F.kind_le; omega
      rw [ite_eq_right h0]
      simp only [G, S.Sd_edge h hk hf h1, sub_self, add_zero]
  have hz : ∑ x ∈ Finset.range M.n ×ˢ Finset.range 6, G x = 0 := by
    refine Finset.sum_involution (fun x _ => if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x)
      g1 (fun x hx hne heq => hne ?_) (fun x hx => ?_) (fun x hx => ?_)
    · have := g1 x hx
      rw [heq] at this
      linarith
    · obtain ⟨hk, hf⟩ := mem x hx
      by_cases h0 : M.kind x.1 x.2 = 0
      · have F := (M.facts h hk).face x.2 hf
        rw [ite_eq_left h0]
        simpa using F.nbr_lt h0
      · rw [ite_eq_right h0]; exact hx
    · obtain ⟨hk, hf⟩ := mem x hx
      by_cases h0 : M.kind x.1 x.2 = 0
      · have F := (M.facts h hk).face x.2 hf
        simp only [ite_eq_left h0, F.nbr_kind h0, F.nbr_nbr h0, ite_true]
      · simp only [ite_eq_right h0]
  linarith [e, hz]

/-- The weak form, used with the error `u − u_h` as the test displacement. -/
lemma weak_e (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, ∫ w in M.B k,
        work (M.C k) (fun i => strain (fun r => S.u' r w) i) (S.ε k w) =
      (∑ k ∈ Finset.range M.n, ∫ w in M.B k, ∑ r ∈ Finset.range 3, ev (M.b k r) w * S.e k r w) +
        ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, M.bd k f (S.e k) := by
  have adm : Adm M (fun k r => S.e k r) (fun k r => S.d k r) := by
    refine ⟨fun k hk r hr => S.e_cont hk hr, fun k hk r hr w hw => S.e_diff hk hr hw,
      fun k hk r hr => S.d_cont hk hr, fun k hk r hr a ha => (S.parts hk hr ha).1,
      fun k hk r hr a ha => (S.parts hk hr ha).2, ?_, ?_⟩
    · intro k hk f hf h0 r hr x _
      simp only [e, ((M.facts h hk).face f hf).nbr_u h0 r hr x]
    · intro k hk f hf h1 r hr hfix x hx
      simp only [e, S.fixed k hk f hf h1 r hr hfix x hx,
        ((M.facts h hk).face f hf).fixed h1 r hr hfix x, sub_self]
  exact S.weak _ _ adm

end Sol

/-! ### The bound -/

/-- The value of a sum built by `foldr`. -/
lemma ev_foldr {α : Type} (l : List α) (F : α → List (List (List ℚ)) → List (List (List ℚ)))
    (g : α → ℝ) (x : ℝ × ℝ × ℝ) (hF : ∀ a acc, ev (F a acc) x = g a + ev acc x) :
    ev (l.foldr F []) x = (l.map g).sum := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp [List.foldr_cons, hF, ih]

namespace Mesh

variable (M : Mesh)

lemma ev_ceps (k : ℕ) (v : Fin 6) (w : ℝ × ℝ × ℝ) :
    ev (M.ceps k v) w = ∑ j, (M.C k v j : ℝ) * ev (M.eps k j) w := by
  rw [ceps, ev_foldr _ _ (fun j => (M.C k v j : ℝ) * ev (M.eps k j) w) w
    (fun j acc => by rw [ev_add, ev_smul]), Fin.sum_univ_def]

lemma ev_q (k : ℕ) (w : ℝ × ℝ × ℝ) :
    ev (M.q k) w = ∑ v, ∑ j, (M.S k v j : ℝ) * (ev (M.tau k v) w * ev (M.tau k j) w) := by
  have inner : ∀ v acc, ev (add (mul (M.tau k v) ((List.finRange 6).foldr (fun j acc' =>
      add (smul (M.S k v j) (M.tau k j)) acc') [])) acc) w =
      ∑ j, (M.S k v j : ℝ) * (ev (M.tau k v) w * ev (M.tau k j) w) + ev acc w := by
    intro v acc
    rw [ev_add, ev_mul, ev_foldr _ _ (fun j => (M.S k v j : ℝ) * ev (M.tau k j) w) w
      (fun j acc => by rw [ev_add, ev_smul]), ← Fin.sum_univ_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [q, ev_foldr _ _ _ w inner, Fin.sum_univ_def]

/-- The strain of the finite element displacement is that of its derivatives. -/
lemma ev_eps (k : ℕ) (i : ℕ) (w : ℝ × ℝ × ℝ) :
    ev (M.eps k i) w = strain (fun r => dP (M.u k r) w) i := by
  unfold eps strain
  split_ifs <;> simp [dP_ua, dAx, ev_add]

end Mesh

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- **The identity behind the bound**, in brick `k`: the energy density of the error is the work
of the true stress on the error minus the work of the loads, minus the divergence of `σ̂ᵀ e`,
plus the work of the stress mismatch on the strain of the error. -/
lemma ident (h : M.ok = true) {k : ℕ} (hk : k < M.n) (w : ℝ × ℝ × ℝ) :
    work (M.C k) (S.ε k w) (S.ε k w) =
      (work (M.C k) (fun i => strain (fun r => S.u' r w) i) (S.ε k w) -
          ∑ r ∈ Finset.range 3, ev (M.b k r) w * S.e k r w) - S.Dv k w +
        (fun v => ev (M.tau k v) w) ⬝ᵥ S.ε k w := by
  have F := M.facts h hk
  set eh : Fin 6 → ℝ := fun i => ev (M.eps k i) w
  have key1 : ∀ i : Fin 6, strain (fun r => S.u' r w) i = S.ε k w i + eh i := by
    intro i
    simp only [ε, eh, Mesh.ev_eps, strain, d, sub_apply]
    split_ifs <;> ring
  have hW : work (M.C k) (fun i => strain (fun r => S.u' r w) i) (S.ε k w) =
      work (M.C k) (S.ε k w) (S.ε k w) + work (M.C k) eh (S.ε k w) := by
    simp only [work_eq, key1, mul_add, Finset.sum_add_distrib]
  have hT : (fun v => ev (M.tau k v) w) ⬝ᵥ S.ε k w =
      (∑ v : Fin 6, ev (M.s k v) w * S.ε k w v) - work (M.C k) eh (S.ε k w) := by
    have ht : ∀ v : Fin 6, ev (M.tau k v) w =
        ev (M.s k v) w - ∑ j, (M.C k v j : ℝ) * eh j := by
      intro v
      simp only [Mesh.tau, sub3, ev_add, ev_smul, Mesh.ev_ceps, eh]
      push_cast
      ring
    simp only [dotProduct, ht, work_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
  have hb := fun r hr => F.bal r hr w
  have b0 := hb 0 (by norm_num)
  have b1 := hb 1 (by norm_num)
  have b2 := hb 2 (by norm_num)
  norm_num [vi] at b0 b1 b2
  have hD : S.Dv k w = (∑ v : Fin 6, ev (M.s k v) w * S.ε k w v) -
      ∑ r ∈ Finset.range 3, ev (M.b k r) w * S.e k r w := by
    simp only [Dv, Fe'_ua, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Fin.sum_univ_six, ε, strain, vi, Mesh.dAx]
    norm_num
    linear_combination (S.e k 0 w) * b0 + (S.e k 1 w) * b1 + (S.e k 2 w) * b2
  rw [hW, hT, hD]
  ring

/-- **The pointwise inequality in brick `k`**: the work of the stress mismatch on the strain of
the error is at most half the density of the bound plus half the energy density. -/
lemma tau_le (h : M.ok = true) {k : ℕ} (hk : k < M.n) (w : ℝ × ℝ × ℝ) :
    (fun v => ev (M.tau k v) w) ⬝ᵥ S.ε k w ≤
      ev (M.q k) w / 2 + work (M.C k) (S.ε k w) (S.ε k w) / 2 := by
  obtain ⟨hSC, hT, hS⟩ := M.mat_real (M.facts h hk).mat
  have := work_le hSC hT hS (fun v => ev (M.tau k v) w) (S.ε k w)
  have hq : ev (M.q k) w = quadForm (M.Sr k) (fun v => ev (M.tau k v) w) := by
    rw [Mesh.ev_q]
    simp only [quadForm, dotProduct, mulVec, Mesh.Sr, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [MatQ.asMat]
    ring
  rw [hq]
  exact this

/-- **The energy of the error is at most `η²`**: if the checks pass (`ok`), then for the true
displacement `u`, whatever it is, `Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ eta2`. -/
theorem energy_le (h : M.ok = true) : S.energy ≤ M.eta2 := by
  set En : ℕ → ℝ × ℝ × ℝ → ℝ := fun k w => work (M.C k) (S.ε k w) (S.ε k w)
  set W : ℕ → ℝ × ℝ × ℝ → ℝ := fun k w =>
    work (M.C k) (fun i => strain (fun r => S.u' r w) i) (S.ε k w)
  set fe : ℕ → ℝ × ℝ × ℝ → ℝ := fun k w => ∑ r ∈ Finset.range 3, ev (M.b k r) w * S.e k r w
  set τ : ℕ → ℝ × ℝ × ℝ → ℝ := fun k w => (fun v => ev (M.tau k v) w) ⬝ᵥ S.ε k w
  -- Integrability.
  have iEn : ∀ k < M.n, IntegrableOn (En k) (M.B k) := fun k hk => S.int_work hk
  have iτ : ∀ k < M.n, IntegrableOn (τ k) (M.B k) := fun k hk => by
    simp only [τ, dotProduct]
    refine integrable_finsetSum _ fun v _ => ?_
    have := M.int_mul (S.ε_int hk v).1 (M.tau k v)
    refine this.congr_fun (fun w _ => ?_) (M.B_meas k)
    simp only [ε]; ring
  have ife : ∀ k < M.n, IntegrableOn (fe k) (M.B k) := fun k hk =>
    M.int_cont (continuousOn_finsetSum _ fun r hr =>
      (continuous_ev _).continuousOn.mul (S.e_cont hk (Finset.mem_range.1 hr)))
  have iq : ∀ k, IntegrableOn (fun w => ev (M.q k) w) (M.B k) := fun k => M.int_poly k _
  have id : ∀ k < M.n, ∀ w, En k w = (W k w - fe k w) - S.Dv k w + τ k w :=
    fun k hk w => S.ident h hk w
  have iW : ∀ k < M.n, IntegrableOn (W k) (M.B k) := fun k hk => by
    refine ((((iEn k hk).add (S.Dv_int hk)).sub (iτ k hk)).add
      (ife k hk)).congr_fun (fun w _ => ?_) (M.B_meas k)
    simp only [Pi.add_apply, Pi.sub_apply, id k hk w]; ring
  -- The divergence terms are the flows through the faces.
  have hD : ∑ k ∈ Finset.range M.n, ∫ w in M.B k, S.Dv k w =
      ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, M.bd k f (S.e k) := by
    rw [← S.faces_eq h]
    exact Finset.sum_congr rfl fun k hk => S.div_e h (Finset.mem_range.1 hk)
  have hWf : ∑ k ∈ Finset.range M.n, ((∫ w in M.B k, W k w) - ∫ w in M.B k, fe k w) =
      ∑ k ∈ Finset.range M.n, ∑ f ∈ Finset.range 6, M.bd k f (S.e k) := by
    rw [Finset.sum_sub_distrib, S.weak_e h]
    ring
  -- The energy is the sum of the integrals of `τ`.
  have hE : S.energy = ∑ k ∈ Finset.range M.n, ∫ w in M.B k, τ k w := by
    have : ∀ k ∈ Finset.range M.n, ∫ w in M.B k, En k w =
        ((∫ w in M.B k, W k w) - ∫ w in M.B k, fe k w) -
          (∫ w in M.B k, S.Dv k w) + ∫ w in M.B k, τ k w := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h0 : IntegrableOn (fun w => W k w - fe k w) (M.B k) := (iW k hk).sub (ife k hk)
      have h1 : IntegrableOn (fun w => W k w - fe k w - S.Dv k w) (M.B k) :=
        h0.sub (S.Dv_int hk)
      calc ∫ w in M.B k, En k w =
            ∫ w in M.B k, ((W k w - fe k w - S.Dv k w) + τ k w) :=
            setIntegral_congr_fun (M.B_meas k) fun w _ => id k hk w
        _ = (∫ w in M.B k, (W k w - fe k w - S.Dv k w)) + ∫ w in M.B k, τ k w :=
            integral_add h1 (iτ k hk)
        _ = ((∫ w in M.B k, (W k w - fe k w)) - ∫ w in M.B k, S.Dv k w) +
              ∫ w in M.B k, τ k w := by
            rw [integral_sub h0 (S.Dv_int hk)]
        _ = _ := by rw [integral_sub (iW k hk) (ife k hk)]
    rw [energy, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hWf,
      hD]
    ring
  -- Each `τ` is at most half of `q` plus half of the energy density.
  have hτ : ∀ k < M.n, ∫ w in M.B k, τ k w ≤
      (∫ w in M.B k, ev (M.q k) w) / 2 + (∫ w in M.B k, En k w) / 2 := by
    intro k hk
    rw [← integral_div, ← integral_div,
      ← integral_add ((iq k).div_const 2) ((iEn k hk).div_const 2)]
    exact setIntegral_mono (iτ k hk) (((iq k).div_const 2).add ((iEn k hk).div_const 2))
      fun w => S.tau_le h hk w
  -- The bound, computed with fractions.
  have hη : (M.eta2 : ℝ) = ∑ k ∈ Finset.range M.n, ∫ w in M.B k, ev (M.q k) w := by
    rw [Mesh.eta2, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have F := M.facts h (Finset.mem_range.1 hk)
    rw [Mesh.B_eq, integral_box _ (F.lt 0 (by norm_num)).le (F.lt 1 (by norm_num)).le
      (F.lt 2 (by norm_num)).le]
    rfl
  have hsum := Finset.sum_le_sum fun k hk => hτ k (Finset.mem_range.1 hk)
  rw [← hE, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hη] at hsum
  have : S.energy = ∑ k ∈ Finset.range M.n, ∫ w in M.B k, En k w := rfl
  rw [← this] at hsum
  linarith

end Sol

end ElasBrick

end Englib
