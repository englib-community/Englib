/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tet.Defs
public import Englib.Core.FiniteElement.Tri
public import Englib.Core.Poly.Tet

/-!
# A proved bound on the error of finite elements on a mesh of tetrahedra (Prager–Synge)

The model, in space: on a solid made of tetrahedra, `−div (a ∇u) + c u = f`, with `a > 0` and
`c ≥ 0` constant on each tetrahedron and `f` a polynomial on each tetrahedron. Each face on the
surface of the solid is either *fixed* (`u = g` there, with `g` a polynomial, which may differ from
face to face) or has a given *inflow*, spread evenly over the face (0 for an insulated face).
Steady heat in a solid part is the usual example: `u` is the temperature, `a` the conductivity, `f`
the heat made per volume, and the inflow of a face a power.

A solver gives an approximation `u_h`, a polynomial on each tetrahedron, and a *balanced flux*
`σ`, three polynomials on each tetrahedron. The checker verifies, exactly with fractions:
* each tetrahedron has its corners in the right order (`J > 0`), `a > 0`, `c ≥ 0`;
* balance: `f + div σ − c u_h = 0` on each tetrahedron;
* on a face shared by two tetrahedra: they have the same three corners there, `u_h` is the same on
  both, and so is the flow of `σ` across the face;
* on a face with a given inflow, `σ` carries exactly that; on a fixed face, `u_h = g`.

Then, for the true solution `u`, whatever it is, the error in energy
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `η² = Σ ∫ |σ − a ∇u_h|² / a`, a fraction
computed exactly (`energy_le`).

What "the true solution" means here (`Sol`): `u` is continuous on each tetrahedron, has a
derivative inside each one, its slope has finite energy, `u = g` on the fixed faces, and it
satisfies the model in the usual *weak* sense (`Sol.weak`). The slope may blow up near corners,
edges and faces, and may jump from one tetrahedron to the next.

What is not checked: that the tetrahedra do not overlap and fill the intended solid once (the sums
run over the tetrahedra as given); that the model fits a real problem. This says nothing about a
real device or its safety.

## Main definitions

* `HyperTet.Mesh`: the data; `Mesh.ok`: the exact checks; `Mesh.eta2`: the bound.
* `HyperTet.Mesh.eta2Par`: the bound with each term rounded up to a short fraction, as checkers
  compute it (`Mesh.eta2_le_eta2Par`).
* `HyperTet.Sol`: a true solution of the model on the mesh.

## Main statements

* `HyperTet.Sol.energy_le`: **the error in energy is at most `eta2`**.

## Summary

- Contents: error bounds for finite elements on meshes of tetrahedra
- Results: **the error in energy is at most a number the checker computes exactly**, whatever the
  true solution, for a solid part in three dimensions
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

open DivTet PolyTet

namespace HyperTet

namespace Mesh

variable (M : Mesh)

/-- **`near` is the mesh itself.** -/
theorem near_eq (k : ℕ) : M.near k = M := by
  simp only [near, Par.near_eq, Par.near3_eq, Par.near4_eq]

theorem okPar_eq : M.okPar = M.ok := by
  simp only [okPar, near_eq]; exact Par.all_eq _ _

/-- **The bound** `η² = Σ ∫ |σ − a ∇u_h|² / a` over the tetrahedra, computed with fractions. -/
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

lemma ev_sub3 (p r : Poly) (w : P3) :
    Poly3.ev (sub3 p r) w = Poly3.ev p w - Poly3.ev r w := by
  simp [sub3, Poly3.ev_add, Poly3.ev_smul]; ring

lemma ev_r (k : ℕ) (j : Fin 3) (w : P3) :
    Poly3.ev (M.r k j) w = Poly3.ev (M.s k j) w - Poly3.ev (M.l k j) w := ev_sub3 _ _ _

lemma pt_cross (P Q R : Pt) : pt (crossQ P Q R) = cross (pt Q - pt P) (pt R - pt P) := by
  ext <;> simp [pt, crossQ, cross]

lemma ev_flux (P Q R : Pt) (s : Fin 3 → Poly) (v : ℝ × ℝ) :
    Poly2.ev (flux P Q R s) v = dot (fun j => Poly3.ev (s j)) (cross (pt Q - pt P) (pt R - pt P))
      (fp (pt P) (pt Q) (pt R) v) := by
  rw [flux, ev_onFace, ← pt_cross]
  simp only [along, Poly3.ev_add, Poly3.ev_smul, dot, pt]
  ring

/-- What `ok` says about one face, for real numbers. -/
structure FaceFacts (k i : ℕ) : Prop where
  kind_le : M.kind k i ≤ 2
  nbr_lt : M.kind k i = 0 → (M.nbr k i).1 < M.n ∧ (M.nbr k i).2 < 4
  nbr_nbr : M.kind k i = 0 → M.nbr (M.nbr k i).1 (M.nbr k i).2 = (k, i)
  nbr_kind : M.kind k i = 0 → M.kind (M.nbr k i).1 (M.nbr k i).2 = 0
  nbr_turned : M.kind k i = 0 → turned (M.fP k i) (M.fQ k i) (M.fR k i)
    (M.fP (M.nbr k i).1 (M.nbr k i).2) (M.fQ (M.nbr k i).1 (M.nbr k i).2)
    (M.fR (M.nbr k i).1 (M.nbr k i).2) = true
  nbr_uh : M.kind k i = 0 → ∀ v : ℝ × ℝ,
    Poly3.ev (M.uh k) (M.on k i v) = Poly3.ev (M.uh (M.nbr k i).1) (M.on k i v)
  nbr_flux : M.kind k i = 0 → ∀ v : ℝ × ℝ,
    dot (fun j => Poly3.ev (sub3 (M.r k j) (M.r (M.nbr k i).1 j)))
      (cross (pt (M.fQ k i) - pt (M.fP k i)) (pt (M.fR k i) - pt (M.fP k i))) (M.on k i v) = 0
  ins : M.kind k i = 1 → ∀ v : ℝ × ℝ,
    dot (fun j => Poly3.ev (M.r k j))
      (cross (pt (M.fQ k i) - pt (M.fP k i)) (pt (M.fR k i) - pt (M.fP k i))) (M.on k i v) =
        2 * M.inflow k i
  fix : M.kind k i = 2 → ∀ v : ℝ × ℝ,
    Poly3.ev (M.uh k) (M.on k i v) = Poly3.ev (M.g k i) (M.on k i v)

lemma faceFacts {k i : ℕ} (h : M.faceOk k i = true) : M.FaceFacts k i := by
  unfold faceOk at h
  by_cases h0 : M.kind k i = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨by omega, fun _ => ⟨h1, h2⟩, fun _ => h3, fun _ => h4, fun _ => h5,
      fun _ v => ?_, fun _ v => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · have := Poly2.ev_eq_zero_of_isZero _ h6 v
      rw [ev_onFace, ev_sub3] at this
      exact sub_eq_zero.1 this
    · have := Poly2.ev_eq_zero_of_isZero _ h7 v
      rw [ev_flux] at this
      exact this
  · by_cases h1 : M.kind k i = 1
    · rw [ite_eq_right h0, ite_eq_left h1] at h
      refine ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
        fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun _ v => ?_,
        fun h => absurd h (by omega)⟩
      have := Poly2.ev_eq_zero_of_isZero _ h v
      rw [Poly2.ev_add, ev_flux] at this
      simp only [Poly2.ev, Poly.ev, mul_zero, add_zero] at this
      push_cast at this
      exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)
    · by_cases h2 : M.kind k i = 2
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at h
        refine ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
          fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h1,
          fun _ v => ?_⟩
        have := Poly2.ev_eq_zero_of_isZero _ h v
        rw [ev_onFace, ev_sub3] at this
        exact sub_eq_zero.1 this
      · simp [h0, h1, h2] at h

/-- What `ok` says about one tetrahedron, for real numbers. -/
structure TetFacts (k : ℕ) : Prop where
  J_pos : 0 < J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (pt (M.p k 3))
  a_pos : (0 : ℝ) < M.a k
  c_nonneg : (0 : ℝ) ≤ M.c k
  bal : ∀ w, Poly3.ev (M.f k) w + ∑ j, Poly3.ev (der j (M.r k j)) w -
    M.c k * Poly3.ev (M.uh k) w = 0
  face : ∀ i < 4, M.FaceFacts k i

lemma tetFacts {k : ℕ} (h : M.tetOk k = true) : M.TetFacts k := by
  simp only [tetOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hJ, ha⟩, hc⟩, hb⟩, s0⟩, s1⟩, s2⟩, s3⟩ := h
  refine ⟨?_, by exact_mod_cast ha, by exact_mod_cast hc, fun w => ?_, fun i hi => ?_⟩
  · have e : J (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2)) (pt (M.p k 3)) =
        ((Jq (M.p k 0) (M.p k 1) (M.p k 2) (M.p k 3) : ℚ) : ℝ) := by
      simp only [J, det3, cross, Jq, crossQ, pt, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
    rw [e]; exact_mod_cast hJ
  · have := Poly3.ev_eq_zero_of_isZero _ hb w
    simp only [bal, Poly3.ev_add, Poly3.ev_smul] at this
    push_cast at this
    rw [Fin.sum_univ_three]
    linarith
  · interval_cases i
    · exact M.faceFacts s0
    · exact M.faceFacts s1
    · exact M.faceFacts s2
    · exact M.faceFacts s3

lemma facts (h : M.ok = true) {k : ℕ} (hk : k < M.n) : M.TetFacts k := by
  simp only [ok, List.all_eq_true, List.mem_range] at h
  exact M.tetFacts (h k hk)

/-! ### Tools for the proof -/

lemma dP_der (p : Poly) (w : P3) (j : Fin 3) : dP p w (E j) = Poly3.ev (der j p) w := by
  fin_cases j
  · exact dP_0 p w
  · exact dP_1 p w
  · exact dP_2 p w

lemma T_compact (k : ℕ) : IsCompact (M.T k) := tet_compact _ _ _ _

lemma T_meas (k : ℕ) : MeasurableSet (M.T k) := (M.T_compact k).isClosed.measurableSet

lemma int_cont {k : ℕ} {h : P3 → ℝ} (hh : ContinuousOn h (M.T k)) : IntegrableOn h (M.T k) :=
  hh.integrableOn_compact (M.T_compact k)

lemma int_mul {k : ℕ} {h : P3 → ℝ} (hh : IntegrableOn h (M.T k)) (p : Poly) :
    IntegrableOn (fun w => h w * Poly3.ev p w) (M.T k) :=
  hh.mul_continuousOn (Poly3.continuous_ev p).continuousOn (M.T_compact k)

lemma int_sum {k : ℕ} {h : Fin 3 → P3 → ℝ} (hh : ∀ j, IntegrableOn (h j) (M.T k)) :
    IntegrableOn (fun w => ∑ j, h j w) (M.T k) := integrable_finsetSum _ fun j _ => hh j

lemma mulOn_eq {k : ℕ} (hF : M.TetFacts k) (p r : Poly) :
    (M.mulOn k p r : ℝ) = ∫ w in M.T k, Poly3.ev p w * Poly3.ev r w :=
  (integral_mul p r hF.J_pos).symm

/-- `|σ − a ∇u_h|² / a` on tetrahedron `k`. -/
noncomputable def missq (k : ℕ) (w : P3) : ℝ :=
  1 / (M.a k : ℝ) * ∑ j, Poly3.ev (M.t k j) w ^ 2

lemma missq_cont (k : ℕ) : ContinuousOn (M.missq k) (M.T k) :=
  (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (Poly3.continuous_ev (M.t k j)).pow 2)).continuousOn

/-- `share` is the integral of `|σ − a ∇u_h|² / a`. -/
lemma share_eq {k : ℕ} (hF : M.TetFacts k) : (M.share k : ℝ) = ∫ w in M.T k, M.missq k w := by
  simp only [missq]
  have hi : ∀ j ∈ Finset.univ, IntegrableOn (fun w => Poly3.ev (M.t k j) w ^ 2) (M.T k) :=
    fun j _ => M.int_cont ((Poly3.continuous_ev (M.t k j)).pow 2).continuousOn
  rw [integral_const_mul, integral_finsetSum _ hi, share]
  push_cast
  simp only [M.mulOn_eq hF, Fin.sum_univ_three, sq]
  ring

/-- **A face seen from its other side: the flow changes its sign.** -/
lemma face_turned {V : Fin 3 → P3 → ℝ} {P Q R P' Q' R' : Pt}
    (h : turned P Q R P' Q' R' = true) :
    face V (pt P') (pt Q') (pt R') = -face V (pt P) (pt Q) (pt R) := by
  simp only [turned, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩
  · exact face_swap V _ _ _
  · rw [face_swap, face_rot V (pt P') (pt R') (pt Q')]
  · rw [face_swap, face_rot]

end Mesh

/-! ### The true solution -/

/-- Test functions for the weak form: one function `v k` per tetrahedron, continuous on the closed
tetrahedron, with a derivative `v' k` inside whose parts have finite integral and finite energy,
taking the same values on both sides of a shared face, and `0` on the fixed faces. -/
structure Adm (M : Mesh) (v : ℕ → P3 → ℝ) (v' : ℕ → P3 → P3 →L[ℝ] ℝ) : Prop where
  cont : ∀ k < M.n, ContinuousOn (v k) (M.T k)
  diff : ∀ k < M.n, ∀ w ∈ M.TO k, HasFDerivAt (v k) (v' k w) w
  int : ∀ k < M.n, ∀ j, IntegrableOn (fun w => v' k w (E j)) (M.T k)
  sq : ∀ k < M.n, ∀ j, IntegrableOn (fun w => v' k w (E j) ^ 2) (M.T k)
  shared : ∀ k < M.n, ∀ i < 4, M.kind k i = 0 → ∀ t ∈ DivTri.T0,
    v k (M.on k i t) = v (M.nbr k i).1 (M.on k i t)
  fixed : ∀ k < M.n, ∀ i < 4, M.kind k i = 2 → ∀ t ∈ DivTri.T0, v k (M.on k i t) = 0

/-- The inflow through the surface, weighted by `v`: over the faces with a given inflow, the inflow
times the average of `v` on the face (the reference triangle has area 1/2). -/
noncomputable def Mesh.inflowOf (M : Mesh) (v : ℕ → P3 → ℝ) : ℝ :=
  ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, if M.kind x.1 x.2 = 1 then
    ∫ t in DivTri.T0, 2 * (M.inflow x.1 x.2 : ℝ) * v x.1 (M.on x.1 x.2 t) else 0

/-- A true solution of the model on the mesh: `u` with derivative `u'`.
* `u` is continuous on each closed tetrahedron and has a derivative inside each one (it may have a
  kink where two of them meet, and its slope may blow up near corners, edges and faces);
* the slope has finite integral and finite energy on each tetrahedron;
* `u = g` on the fixed faces;
* `weak`: the model holds in the weak sense, the usual meaning of a solution of
  `−div (a ∇u) + c u = f` with given inflows and fixed faces: for every test function `v`,
  `Σ ∫ (a ∇u · ∇v + c u v) = Σ ∫ f v + (the inflow weighted by v)`. -/
structure Sol (M : Mesh) where
  /-- The true solution. -/
  u : P3 → ℝ
  /-- Its derivative, inside the tetrahedra. -/
  u' : P3 → P3 →L[ℝ] ℝ
  cont : ∀ k < M.n, ContinuousOn u (M.T k)
  diff : ∀ k < M.n, ∀ w ∈ M.TO k, HasFDerivAt u (u' w) w
  int : ∀ k < M.n, ∀ j, IntegrableOn (fun w => u' w (E j)) (M.T k)
  sq : ∀ k < M.n, ∀ j, IntegrableOn (fun w => u' w (E j) ^ 2) (M.T k)
  fixed : ∀ k < M.n, ∀ i < 4, M.kind k i = 2 → ∀ t ∈ DivTri.T0,
    u (M.on k i t) = Poly3.ev (M.g k i) (M.on k i t)
  weak : ∀ v v', Adm M v v' →
    ∑ k ∈ Finset.range M.n, ∫ w in M.T k,
        ((M.a k : ℝ) * ∑ j, u' w (E j) * v' k w (E j) + (M.c k : ℝ) * u w * v k w) =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k, (Poly3.ev (M.f k) w * v k w +
        ∑ j, Poly3.ev (M.l k j) w * v' k w (E j))) + M.inflowOf v

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- The error `u − u_h` on tetrahedron `k`. -/
noncomputable def e (k : ℕ) (w : P3) : ℝ := S.u w - Poly3.ev (M.uh k) w

/-- The error in slope along direction `j` on tetrahedron `k`. -/
noncomputable def ed (k : ℕ) (j : Fin 3) (w : P3) : ℝ :=
  S.u' w (E j) - Poly3.ev (der j (M.uh k)) w

/-- **The error in energy**: `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` over the tetrahedra. -/
noncomputable def energy : ℝ :=
  ∑ k ∈ Finset.range M.n, ∫ w in M.T k,
    ((M.a k : ℝ) * ∑ j, S.ed k j w ^ 2 + (M.c k : ℝ) * S.e k w ^ 2)

lemma e_cont {k : ℕ} (hk : k < M.n) : ContinuousOn (S.e k) (M.T k) :=
  (S.cont k hk).sub (Poly3.continuous_ev _).continuousOn

lemma int_ed {k : ℕ} (hk : k < M.n) (j : Fin 3) : IntegrableOn (S.ed k j) (M.T k) :=
  (S.int k hk j).sub (M.int_cont (Poly3.continuous_ev _).continuousOn)

lemma int_ed2 {k : ℕ} (hk : k < M.n) (j : Fin 3) :
    IntegrableOn (fun w => S.ed k j w ^ 2) (M.T k) := by
  set p := der j (M.uh k) with hp
  have h := ((S.sq k hk j).sub ((M.int_mul (S.int k hk j) p).const_mul 2)).add
    (M.int_cont (Poly3.continuous_ev (Poly3.mul p p)).continuousOn)
  refine IntegrableOn.congr_fun h (fun w _ => ?_) (M.T_meas k)
  simp only [Pi.add_apply, Pi.sub_apply, Poly3.ev_mul, ed, ← hp]
  ring

/-- The field `ρ (u − u_h)` on tetrahedron `k`. -/
noncomputable def fld (k : ℕ) (j : Fin 3) (w : P3) : ℝ := Poly3.ev (M.r k j) w * S.e k w

/-- The flow of `ρ (u − u_h)` out through face `i` of tetrahedron `k`. -/
noncomputable def Sd (k i : ℕ) : ℝ :=
  face (S.fld k) (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i))

/-- The divergence theorem for `ρ (u − u_h)` on tetrahedron `k`. -/
lemma div_k {k : ℕ} (hk : k < M.n) (hF : M.TetFacts k) :
    ∫ w in M.T k, ((∑ j, Poly3.ev (der j (M.r k j)) w) * S.e k w +
        ∑ j, Poly3.ev (M.r k j) w * S.ed k j w) =
      S.Sd k 0 + S.Sd k 1 + S.Sd k 2 + S.Sd k 3 := by
  set V' : Fin 3 → P3 → P3 →L[ℝ] ℝ := fun i w =>
    Poly3.ev (M.r k i) w • (S.u' w - dP (M.uh k) w) + S.e k w • dP (M.r k i) w with hV'
  have v : ∀ i w j, V' i w (E j) =
      Poly3.ev (M.r k i) w * S.ed k j w + S.e k w * Poly3.ev (der j (M.r k i)) w := by
    intro i w j
    simp only [hV', add_apply, smul_apply, sub_apply, Mesh.dP_der, smul_eq_mul, ed]
  have h := integral_div_tet hF.J_pos (V := S.fld k) (V' := V')
    (fun i => (Poly3.continuous_ev _).continuousOn.mul (S.e_cont hk))
    (fun i w hw => (Poly3.hasFDerivAt_ev (M.r k i) w).mul
      ((S.diff k hk w hw).sub (Poly3.hasFDerivAt_ev (M.uh k) w)))
    (fun i j => by
      have h := (M.int_mul (S.int_ed hk j) (M.r k i)).add
        (M.int_cont ((S.e_cont hk).mul (Poly3.continuous_ev (der j (M.r k i))).continuousOn))
      refine IntegrableOn.congr_fun h (fun w _ => ?_) (M.T_meas k)
      simp only [Pi.add_apply, Pi.mul_apply, v]
      ring)
  refine Eq.trans (setIntegral_congr_fun (M.T_meas k) fun w _ => ?_) h
  simp only [v, Fin.sum_univ_three]
  ring

/-- On a shared face, the flows out of the two tetrahedra cancel. -/
lemma Sd_pair (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 4) (h0 : M.kind k i = 0) :
    S.Sd k i + S.Sd (M.nbr k i).1 (M.nbr k i).2 = 0 := by
  have F := (M.facts h hk).face i hi
  set k' := (M.nbr k i).1
  set i' := (M.nbr k i).2
  have e2 : S.Sd k' i' =
      -face (S.fld k') (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) :=
    Mesh.face_turned (F.nbr_turned h0)
  have e1 : S.Sd k i = face (S.fld k') (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) := by
    refine setIntegral_congr_fun DivTri.T0_meas fun v _ => ?_
    have hu := F.nbr_uh h0 v
    have hf := F.nbr_flux h0 v
    change Poly3.ev (M.uh k) _ = Poly3.ev (M.uh k') _ at hu
    simp only [Mesh.on, dot, Mesh.ev_sub3] at hu hf
    simp only [dot, fld]
    set w := fp (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) v
    have he : S.e k w = S.e k' w := by simp only [e, hu]
    simp only [he]
    linear_combination (S.e k' w) * hf
  rw [e1, e2]; ring

/-- On a fixed face, the flow of `ρ (u − u_h)` is 0. On a face with a given inflow, it is that
inflow weighted by the error. -/
lemma Sd_edge (h : M.ok = true) {k i : ℕ} (hk : k < M.n) (hi : i < 4) (h0 : M.kind k i ≠ 0) :
    S.Sd k i = if M.kind k i = 1 then
      ∫ t in DivTri.T0, 2 * (M.inflow k i : ℝ) * S.e k (M.on k i t) else 0 := by
  have F := (M.facts h hk).face i hi
  have hk12 : M.kind k i = 1 ∨ M.kind k i = 2 := by have := F.kind_le; omega
  rw [Sd, face, fi]
  rcases hk12 with h1 | h2
  · rw [ite_eq_left h1]
    refine setIntegral_congr_fun DivTri.T0_meas fun v _ => ?_
    have hf := F.ins h1 v
    simp only [Mesh.on, dot] at hf ⊢
    simp only [fld]
    set w := fp (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) v
    linear_combination (S.e k w) * hf
  · rw [ite_eq_right (by omega)]
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) DivTri.T0_meas fun v hv => ?_).trans
      (by simp)
    have h3 : S.e k (M.on k i v) = 0 := by
      rw [e, S.fixed k hk i hi h2 v hv, F.fix h2 v, sub_self]
    simp only [Mesh.on] at h3
    simp only [dot, fld, h3, mul_zero, zero_mul, add_zero]

/-- **The flows of `ρ (u − u_h)` through all the faces add up to the inflow weighted by the
error**: they cancel on shared faces and are 0 on fixed ones. -/
lemma faces_sum (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, (S.Sd k 0 + S.Sd k 1 + S.Sd k 2 + S.Sd k 3) = M.inflowOf S.e := by
  have e : ∑ k ∈ Finset.range M.n, (S.Sd k 0 + S.Sd k 1 + S.Sd k 2 + S.Sd k 3) =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, S.Sd x.1 x.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_range_succ]
  rw [e, Mesh.inflowOf, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have mem : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 4, x.1 < M.n ∧ x.2 < 4 := by
    intro x hx; simpa using hx
  -- What is left of each face.
  set r : ℕ × ℕ → ℝ := fun x => S.Sd x.1 x.2 - if M.kind x.1 x.2 = 1 then
    ∫ t in DivTri.T0, 2 * (M.inflow x.1 x.2 : ℝ) * S.e x.1 (M.on x.1 x.2 t) else 0 with hr
  have r0 : ∀ x : ℕ × ℕ, M.kind x.1 x.2 = 0 → r x = S.Sd x.1 x.2 := fun x h0 => by
    simp only [hr]; rw [ite_eq_right (by omega), sub_zero]
  have g1 : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 4,
      r x + r (if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x) = 0 := by
    intro x hx
    obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (M.facts h hk).face x.2 hi
      rw [ite_eq_left h0, r0 x h0, r0 _ (F.nbr_kind h0)]
      exact S.Sd_pair h hk hi h0
    · have : r x = 0 := sub_eq_zero.2 (S.Sd_edge h hk hi h0)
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

/-- The weak form, used with the error `u − u_h` as the test function. -/
lemma weak_e (h : M.ok = true) :
    ∑ k ∈ Finset.range M.n, ∫ w in M.T k,
        ((M.a k : ℝ) * ∑ j, S.u' w (E j) * S.ed k j w + (M.c k : ℝ) * S.u w * S.e k w) =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k, (Poly3.ev (M.f k) w * S.e k w +
        ∑ j, Poly3.ev (M.l k j) w * S.ed k j w)) + M.inflowOf S.e := by
  have w1 : ∀ k w j, (S.u' w - dP (M.uh k) w) (E j) = S.ed k j w := by
    intro k w j; simp only [sub_apply, Mesh.dP_der, ed]
  have adm : Adm M (fun k => S.e k) (fun k w => S.u' w - dP (M.uh k) w) := by
    refine ⟨fun k hk => S.e_cont hk,
      fun k hk w hw => (S.diff k hk w hw).sub (Poly3.hasFDerivAt_ev (M.uh k) w), ?_, ?_, ?_, ?_⟩
    · intro k hk j; simp only [w1]; exact S.int_ed hk j
    · intro k hk j; simp only [w1]; exact S.int_ed2 hk j
    · intro k hk i hi h0 t _
      simp only [e, ((M.facts h hk).face i hi).nbr_uh h0 t]
    · intro k hk i hi h2 t ht
      simp only [e, S.fixed k hk i hi h2 t ht, ((M.facts h hk).face i hi).fix h2 t, sub_self]
  have := S.weak _ _ adm
  simpa only [w1] using this

/-- **The error in energy is at most `η²`**: if the checks pass (`ok`), then for the true
solution `u`, whatever it is, `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ eta2`. -/
theorem energy_le (h : M.ok = true) : S.energy ≤ M.eta2 := by
  -- The parts, per tetrahedron.
  set W : ℕ → P3 → ℝ := fun k w =>
    (M.a k : ℝ) * ∑ j, S.u' w (E j) * S.ed k j w + (M.c k : ℝ) * S.u w * S.e k w
  set D : ℕ → P3 → ℝ := fun k w =>
    (∑ j, Poly3.ev (der j (M.r k j)) w) * S.e k w + ∑ j, Poly3.ev (M.r k j) w * S.ed k j w
  set τ : ℕ → P3 → ℝ := fun k w => ∑ j, S.ed k j w * Poly3.ev (M.t k j) w
  set En : ℕ → P3 → ℝ := fun k w =>
    (M.a k : ℝ) * ∑ j, S.ed k j w ^ 2 + (M.c k : ℝ) * S.e k w ^ 2
  set fe : ℕ → P3 → ℝ := fun k w =>
    Poly3.ev (M.f k) w * S.e k w + ∑ j, Poly3.ev (M.l k j) w * S.ed k j w
  have t_ev : ∀ k j w, Poly3.ev (M.t k j) w =
      Poly3.ev (M.s k j) w - (M.a k : ℝ) * Poly3.ev (der j (M.uh k)) w := by
    intro k j w; rw [Mesh.t, Mesh.ev_sub3, Poly3.ev_smul]
  -- Integrability.
  have iEn : ∀ k < M.n, IntegrableOn (En k) (M.T k) := fun k hk =>
    ((M.int_sum fun j => S.int_ed2 hk j).const_mul _).add
      ((M.int_cont ((S.e_cont hk).pow 2)).const_mul _)
  have iτ : ∀ k < M.n, IntegrableOn (τ k) (M.T k) := fun k hk =>
    M.int_sum fun j => M.int_mul (S.int_ed hk j) _
  have iD : ∀ k < M.n, IntegrableOn (D k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((S.e_cont hk).mul
      (continuous_finsetSum Finset.univ fun j _ =>
        Poly3.continuous_ev (der j (M.r k j))).continuousOn)
    have h2 := M.int_sum fun j => M.int_mul (S.int_ed hk j) (M.r k j)
    refine IntegrableOn.congr_fun (h1.add h2) (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, D, Fin.sum_univ_three]; ring
  have ife : ∀ k < M.n, IntegrableOn (fe k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((S.e_cont hk).mul (Poly3.continuous_ev (M.f k)).continuousOn)
    have h2 := M.int_sum fun j => M.int_mul (S.int_ed hk j) (M.l k j)
    refine IntegrableOn.congr_fun (h1.add h2) (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, fe, Fin.sum_univ_three]; ring
  have iq : ∀ k, IntegrableOn (M.missq k) (M.T k) := fun k => M.int_cont (M.missq_cont k)
  -- The identity `En = (W − f e) − D + τ`, from the balance.
  have ident : ∀ k < M.n, ∀ w, En k w = (W k w - fe k w) - D k w + τ k w := by
    intro k hk w
    have hb := (M.facts h hk).bal w
    simp only [En, W, fe, D, τ, t_ev, Mesh.ev_r, ed, e, Fin.sum_univ_three] at hb ⊢
    linear_combination (S.u w - Poly3.ev (M.uh k) w) * hb
  have iW : ∀ k < M.n, IntegrableOn (W k) (M.T k) := fun k hk => by
    refine IntegrableOn.congr_fun ((((iEn k hk).add (iD k hk)).sub (iτ k hk)).add (ife k hk))
      (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.sub_apply, ident k hk w]; ring
  -- The energy is the sum of the integrals of `τ`.
  have hD : ∑ k ∈ Finset.range M.n, ∫ w in M.T k, D k w = M.inflowOf S.e := by
    rw [← S.faces_sum h]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact S.div_k (Finset.mem_range.1 hk) (M.facts h (Finset.mem_range.1 hk))
  have hWf : ∑ k ∈ Finset.range M.n, ((∫ w in M.T k, W k w) - ∫ w in M.T k, fe k w) =
      M.inflowOf S.e := by
    rw [Finset.sum_sub_distrib, S.weak_e h]
    exact add_sub_cancel_left (_ : ℝ) _
  have hE : S.energy = ∑ k ∈ Finset.range M.n, ∫ w in M.T k, τ k w := by
    have : ∀ k ∈ Finset.range M.n, ∫ w in M.T k, En k w =
        ((∫ w in M.T k, W k w) - ∫ w in M.T k, fe k w) - (∫ w in M.T k, D k w) +
          ∫ w in M.T k, τ k w := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h0 : IntegrableOn (fun w => W k w - fe k w) (M.T k) := (iW k hk).sub (ife k hk)
      have h1 : IntegrableOn (fun w => W k w - fe k w - D k w) (M.T k) := h0.sub (iD k hk)
      calc ∫ w in M.T k, En k w = ∫ w in M.T k, ((W k w - fe k w - D k w) + τ k w) :=
            setIntegral_congr_fun (M.T_meas k) fun w _ => ident k hk w
        _ = (∫ w in M.T k, (W k w - fe k w - D k w)) + ∫ w in M.T k, τ k w :=
            integral_add h1 (iτ k hk)
        _ = ((∫ w in M.T k, (W k w - fe k w)) - ∫ w in M.T k, D k w) + ∫ w in M.T k, τ k w := by
            rw [integral_sub h0 (iD k hk)]
        _ = _ := by rw [integral_sub (iW k hk) (ife k hk)]
    rw [energy, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hWf,
      hD]
    ring
  -- Each `τ` is at most half of `q` plus half of the energy density.
  have hτ : ∀ k < M.n, ∫ w in M.T k, τ k w ≤
      (∫ w in M.T k, M.missq k w) / 2 + (∫ w in M.T k, En k w) / 2 := by
    intro k hk
    have F := M.facts h hk
    rw [← integral_div, ← integral_div,
      ← integral_add ((iq k).div_const 2) ((iEn k hk).div_const 2)]
    refine setIntegral_mono (iτ k hk) (((iq k).div_const 2).add ((iEn k hk).div_const 2))
      fun w => ?_
    have hq : M.missq k w = 1 / (M.a k : ℝ) * ∑ j, Poly3.ev (M.t k j) w ^ 2 := rfl
    have ha := F.a_pos
    have hc := F.c_nonneg
    set A : ℝ := (M.a k : ℝ)
    have key : 1 / A * (∑ j, Poly3.ev (M.t k j) w ^ 2) / 2 + (A * ∑ j, S.ed k j w ^ 2 +
        (M.c k : ℝ) * S.e k w ^ 2) / 2 - ∑ j, S.ed k j w * Poly3.ev (M.t k j) w =
        (∑ j, (Poly3.ev (M.t k j) w - A * S.ed k j w) ^ 2) / (2 * A) +
          (M.c k : ℝ) * S.e k w ^ 2 / 2 := by
      simp only [Fin.sum_univ_three]
      field_simp; ring
    have pos : 0 ≤ (∑ j, (Poly3.ev (M.t k j) w - A * S.ed k j w) ^ 2) / (2 * A) +
        (M.c k : ℝ) * S.e k w ^ 2 / 2 :=
      add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        (div_nonneg (mul_nonneg hc (sq_nonneg _)) zero_le_two)
    simp only [τ, En, hq]
    linarith
  -- The bound, computed with fractions.
  have hη : (M.eta2 : ℝ) = ∑ k ∈ Finset.range M.n, ∫ w in M.T k, M.missq k w := by
    rw [Mesh.eta2, Rat.cast_sum]
    exact Finset.sum_congr rfl fun k hk => M.share_eq (M.facts h (Finset.mem_range.1 hk))
  have hsum := Finset.sum_le_sum fun k hk => hτ k (Finset.mem_range.1 hk)
  rw [← hE, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← hη] at hsum
  have : S.energy = ∑ k ∈ Finset.range M.n, ∫ w in M.T k, En k w := rfl
  rw [← this] at hsum
  linarith

end Sol

end HyperTet

end Englib
