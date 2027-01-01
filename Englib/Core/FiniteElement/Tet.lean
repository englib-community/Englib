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

A face can also exchange with its surroundings (kind 3): what flows in is `q − h u`, spread over the
face, with `h > 0`. This is heat lost to the air (Newton's law of cooling). There `σ` may be
anything, and its mismatch counts in the bound.

Then, for the true solution `u`, whatever it is, the error in energy
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)`, plus `h` times the average of `(u − u_h)²` on each face that
exchanges, is at most `η² = Σ ∫ |σ − a ∇u_h|² / a` plus the mismatch on these faces, a fraction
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

/-- **`tab` is the mesh itself.** -/
theorem tab_eq : M.tab = M := by
  have e : (fun k (j : Fin 3) => if j = 0 then M.s k 0 else if j = 1 then M.s k 1 else M.s k 2) =
      M.s := by
    funext k j
    fin_cases j <;> rfl
  simp only [tab, Par.tab_eq, e]

theorem okPar_eq : M.okPar = M.ok := by
  simp only [okPar, near_eq]; exact Par.all_eq _ _

/-- **The bound** `η² = Σ ∫ |σ − a ∇u_h|² / a` over the tetrahedra, plus the mismatch on the faces
that exchange, computed with fractions. -/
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
  kind_le : M.kind k i ≤ 3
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
  h_pos : M.kind k i = 3 → (0 : ℝ) < M.h k i

lemma faceFacts {k i : ℕ} (h : M.faceOk k i = true) : M.FaceFacts k i := by
  unfold faceOk at h
  by_cases h0 : M.kind k i = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨by omega, fun _ => ⟨h1, h2⟩, fun _ => h3, fun _ => h4, fun _ => h5,
      fun _ v => ?_, fun _ v => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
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
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      have := Poly2.ev_eq_zero_of_isZero _ h v
      rw [Poly2.ev_add, ev_flux] at this
      simp only [Poly2.ev, Poly.ev, mul_zero, add_zero] at this
      push_cast at this
      exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans this)
    · by_cases h2 : M.kind k i = 2
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at h
        refine ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
          fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h1,
          fun _ v => ?_, fun h => absurd h (by omega)⟩
        have := Poly2.ev_eq_zero_of_isZero _ h v
        rw [ev_onFace, ev_sub3] at this
        exact sub_eq_zero.1 this
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨by omega, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0,
          fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h0, fun h => absurd h h1,
          fun h => absurd h h2, fun _ => by exact_mod_cast h.2⟩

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

/-- What the checks say about all the tetrahedra, for real numbers. -/
def Facts : Prop := ∀ ⦃k : ℕ⦄, k < M.n → M.TetFacts k

lemma allFacts (h : M.ok = true) : M.Facts := fun _ hk => M.facts h hk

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

/-- `volShare` is the integral of `|σ − a ∇u_h|² / a`. -/
lemma share_eq {k : ℕ} (hF : M.TetFacts k) : (M.volShare k : ℝ) =
    ∫ w in M.T k, M.missq k w := by
  simp only [missq]
  have hi : ∀ j ∈ Finset.univ, IntegrableOn (fun w => Poly3.ev (M.t k j) w ^ 2) (M.T k) :=
    fun j _ => M.int_cont ((Poly3.continuous_ev (M.t k j)).pow 2).continuousOn
  rw [integral_const_mul, integral_finsetSum _ hi, volShare]
  push_cast
  simp only [M.mulOn_eq hF, Fin.sum_univ_three, sq]
  ring

/-- The point `on k i t` of a face lies in the closed tetrahedron. -/
lemma on_mem {k i : ℕ} (hi : i < 4) {t : ℝ × ℝ} (ht : t ∈ DivTri.T0) : M.on k i t ∈ M.T k := by
  obtain ⟨h1, h2, h3⟩ := ht
  have key : ∀ q ∈ K0, M.on k i t = phi (pt (M.p k 0)) (pt (M.p k 1)) (pt (M.p k 2))
      (pt (M.p k 3)) q → M.on k i t ∈ M.T k := fun q hq e => e ▸ mem_image_of_mem _ hq
  interval_cases i
  · refine key (1 - t.1 - t.2, t) ⟨by simp only; linarith, h1, h2, by simp only; linarith⟩ ?_
    rw [phi, L_apply]
    ext <;> simp [on, fp, fP, fQ, fR, fc] <;> ring
  · refine key (0, (t.2, t.1)) ⟨le_rfl, h2, h1, by simp only; linarith⟩ ?_
    rw [phi, L_apply]
    ext <;> simp [on, fp, fP, fQ, fR, fc] <;> ring
  · refine key (t.1, (0, t.2)) ⟨h1, le_rfl, h2, by simp only; linarith⟩ ?_
    rw [phi, L_apply]
    ext <;> simp [on, fp, fP, fQ, fR, fc]
  · refine key (t.2, (t.1, 0)) ⟨h2, h1, le_rfl, by simp only; linarith⟩ ?_
    rw [phi, L_apply]
    ext <;> simp [on, fp, fP, fQ, fR, fc] <;> ring

/-- A function continuous on a tetrahedron, on one of its faces: it has a finite integral. -/
lemma int_on {k i : ℕ} (hi : i < 4) {u : P3 → ℝ} (hu : ContinuousOn u (M.T k)) :
    IntegrableOn (fun t => u (M.on k i t)) DivTri.T0 :=
  fi_int hu fun _ ht => M.on_mem hi ht

/-- The mismatch on a face of kind 3, as a function on the tetrahedron. -/
noncomputable def fmiss (k i : ℕ) (w : P3) : ℝ :=
  dot (fun j => Poly3.ev (M.r k j))
    (cross (pt (M.fQ k i) - pt (M.fP k i)) (pt (M.fR k i) - pt (M.fP k i))) w -
      2 * M.inflow k i + 2 * M.h k i * Poly3.ev (M.uh k) w

lemma fmiss_cont (k i : ℕ) : Continuous (M.fmiss k i) := by
  have hr := fun j => Poly3.continuous_ev (M.r k j)
  have hu := Poly3.continuous_ev (M.uh k)
  unfold fmiss dot
  fun_prop

lemma ev_faceMiss (k i : ℕ) (v : ℝ × ℝ) :
    Poly2.ev (M.faceMiss k i) v = M.fmiss k i (M.on k i v) := by
  simp only [faceMiss, Poly2.ev_add, Poly2.ev_smul, ev_flux, ev_onFace, Poly2.ev, Poly.ev, fmiss,
    on]
  push_cast; ring

/-- `faceShare` is the integral of the square of the mismatch over `2 h`. -/
lemma faceShare_eq (k i : ℕ) : (M.faceShare k i : ℝ) = if M.kind k i = 3 then
    ∫ t in DivTri.T0, M.fmiss k i (M.on k i t) ^ 2 / (2 * M.h k i) else 0 := by
  unfold faceShare
  split_ifs
  · push_cast
    rw [← integral_ref, integral_div]
    simp only [Poly2.ev_mul, ev_faceMiss, sq]
  · simp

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

/-- The inflow through the surface, weighted by `v`: over the faces with a given inflow or an
exchange, the amount times the average of `v` on the face (the reference triangle has area 1/2). -/
noncomputable def Mesh.inflowOf (M : Mesh) (v : ℕ → P3 → ℝ) : ℝ :=
  ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4,
    if M.kind x.1 x.2 = 1 ∨ M.kind x.1 x.2 = 3 then
      ∫ t in DivTri.T0, 2 * (M.inflow x.1 x.2 : ℝ) * v x.1 (M.on x.1 x.2 t) else 0

/-- What the exchange with the surroundings adds to the form: over the faces of kind 3, `h` times
the average of `v w` on the face. -/
noncomputable def Mesh.exch (M : Mesh) (v w : ℕ → P3 → ℝ) : ℝ :=
  ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, if M.kind x.1 x.2 = 3 then
    ∫ t in DivTri.T0, 2 * (M.h x.1 x.2 : ℝ) * (v x.1 (M.on x.1 x.2 t) * w x.1 (M.on x.1 x.2 t))
      else 0

/-- A function that could be a true solution: everything a solution of the model on the mesh must
be, except that it solves it. `u` has the derivative `u'`.
* `u` is continuous on each closed tetrahedron and has a derivative inside each one (it may have a
  kink where two of them meet, and its slope may blow up near corners, edges and faces);
* the slope has finite integral and finite energy on each tetrahedron;
* `u = g` on the fixed faces. -/
structure Pre (M : Mesh) where
  /-- The function. -/
  u : P3 → ℝ
  /-- Its derivative, inside the tetrahedra. -/
  u' : P3 → P3 →L[ℝ] ℝ
  cont : ∀ k < M.n, ContinuousOn u (M.T k)
  diff : ∀ k < M.n, ∀ w ∈ M.TO k, HasFDerivAt u (u' w) w
  int : ∀ k < M.n, ∀ j, IntegrableOn (fun w => u' w (E j)) (M.T k)
  sq : ∀ k < M.n, ∀ j, IntegrableOn (fun w => u' w (E j) ^ 2) (M.T k)
  fixed : ∀ k < M.n, ∀ i < 4, M.kind k i = 2 → ∀ t ∈ DivTri.T0,
    u (M.on k i t) = Poly3.ev (M.g k i) (M.on k i t)

/-- What is missing in the weak form of the model for the function `S`, with the test function `v`:
`Σ ∫ (a ∇u · ∇v + c u v) + (h times the average of u v) − Σ ∫ f v − (the inflow weighted by v)`,
with the average on the faces that exchange. It is 0 for every `v` when `S` solves the model. -/
noncomputable def Pre.defect {M : Mesh} (S : Pre M) (v : ℕ → P3 → ℝ)
    (v' : ℕ → P3 → P3 →L[ℝ] ℝ) : ℝ :=
  (∑ k ∈ Finset.range M.n, ∫ w in M.T k,
      ((M.a k : ℝ) * ∑ j, S.u' w (E j) * v' k w (E j) + (M.c k : ℝ) * S.u w * v k w)) +
    M.exch (fun _ => S.u) v -
  ((∑ k ∈ Finset.range M.n, ∫ w in M.T k, (Poly3.ev (M.f k) w * v k w +
    ∑ j, Poly3.ev (M.l k j) w * v' k w (E j))) + M.inflowOf v)

/-- A true solution of the model on the mesh: a function of the right kind (`Pre`) for which
* `weak`: the model holds in the weak sense, the usual meaning of a solution of
  `−div (a ∇u) + c u = f` with given inflows and fixed faces: for every test function `v`,
  `Σ ∫ (a ∇u · ∇v + c u v) + (h times the average of u v) = Σ ∫ f v + (the inflow weighted by v)`,
  with the average on the faces that exchange. -/
structure Sol (M : Mesh) extends Pre M where
  weak : ∀ v v', Adm M v v' →
    (∑ k ∈ Finset.range M.n, ∫ w in M.T k,
        ((M.a k : ℝ) * ∑ j, u' w (E j) * v' k w (E j) + (M.c k : ℝ) * u w * v k w)) +
          M.exch (fun _ => u) v =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k, (Poly3.ev (M.f k) w * v k w +
        ∑ j, Poly3.ev (M.l k j) w * v' k w (E j))) + M.inflowOf v

namespace Pre

variable {M : Mesh} (S : Pre M)

/-- The error `u − u_h` on tetrahedron `k`. -/
noncomputable def e (k : ℕ) (w : P3) : ℝ := S.u w - Poly3.ev (M.uh k) w

/-- The error in slope along direction `j` on tetrahedron `k`. -/
noncomputable def ed (k : ℕ) (j : Fin 3) (w : P3) : ℝ :=
  S.u' w (E j) - Poly3.ev (der j (M.uh k)) w

/-- **The error in energy**: `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` over the tetrahedra, plus `h`
times the average of `(u − u_h)²` on each face that exchanges with its surroundings. -/
noncomputable def energy : ℝ :=
  (∑ k ∈ Finset.range M.n, ∫ w in M.T k,
    ((M.a k : ℝ) * ∑ j, S.ed k j w ^ 2 + (M.c k : ℝ) * S.e k w ^ 2)) + M.exch S.e S.e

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

/-- The error `u − u_h` is a test function. -/
lemma adm_e (h : M.Facts) : Adm M (fun k => S.e k) (fun k w => S.u' w - dP (M.uh k) w) := by
  have w1 : ∀ k w j, (S.u' w - dP (M.uh k) w) (E j) = S.ed k j w := by
    intro k w j; simp only [sub_apply, Mesh.dP_der, ed]
  refine ⟨fun k hk => S.e_cont hk,
    fun k hk w hw => (S.diff k hk w hw).sub (Poly3.hasFDerivAt_ev (M.uh k) w), ?_, ?_, ?_, ?_⟩
  · intro k hk j; simp only [w1]; exact S.int_ed hk j
  · intro k hk j; simp only [w1]; exact S.int_ed2 hk j
  · intro k hk i hi h0 t _
    simp only [e, ((h hk).face i hi).nbr_uh h0 t]
  · intro k hk i hi h2 t ht
    simp only [e, S.fixed k hk i hi h2 t ht, ((h hk).face i hi).fix h2 t, sub_self]

end Pre

/-! ### The divergence theorem with a test function -/

namespace Adm

variable {M : Mesh} {v : ℕ → P3 → ℝ} {v' : ℕ → P3 → P3 →L[ℝ] ℝ}

/-- The field `ρ v` on tetrahedron `k`. -/
noncomputable def fld (M : Mesh) (v : ℕ → P3 → ℝ) (k : ℕ) (j : Fin 3) (w : P3) : ℝ :=
  Poly3.ev (M.r k j) w * v k w

/-- The flow of `ρ v` out through face `i` of tetrahedron `k`. -/
noncomputable def Sd (M : Mesh) (v : ℕ → P3 → ℝ) (k i : ℕ) : ℝ :=
  face (fld M v k) (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i))

/-- The divergence theorem for `ρ v` on tetrahedron `k`. -/
lemma div_k (H : Adm M v v') {k : ℕ} (hk : k < M.n) (hF : M.TetFacts k) :
    ∫ w in M.T k, ((∑ j, Poly3.ev (der j (M.r k j)) w) * v k w +
        ∑ j, Poly3.ev (M.r k j) w * v' k w (E j)) =
      Sd M v k 0 + Sd M v k 1 + Sd M v k 2 + Sd M v k 3 := by
  set V' : Fin 3 → P3 → P3 →L[ℝ] ℝ := fun i w =>
    Poly3.ev (M.r k i) w • v' k w + v k w • dP (M.r k i) w with hV'
  have e : ∀ i w j, V' i w (E j) =
      Poly3.ev (M.r k i) w * v' k w (E j) + v k w * Poly3.ev (der j (M.r k i)) w := by
    intro i w j
    simp only [hV', add_apply, smul_apply, Mesh.dP_der, smul_eq_mul]
  have h := integral_div_tet hF.J_pos (V := fld M v k) (V' := V')
    (fun i => (Poly3.continuous_ev _).continuousOn.mul (H.cont k hk))
    (fun i w hw => (Poly3.hasFDerivAt_ev (M.r k i) w).mul (H.diff k hk w hw))
    (fun i j => by
      have h := (M.int_mul (H.int k hk j) (M.r k i)).add
        (M.int_cont ((H.cont k hk).mul (Poly3.continuous_ev (der j (M.r k i))).continuousOn))
      refine IntegrableOn.congr_fun h (fun w _ => ?_) (M.T_meas k)
      simp only [Pi.add_apply, Pi.mul_apply, e]
      ring)
  refine Eq.trans (setIntegral_congr_fun (M.T_meas k) fun w _ => ?_) h
  simp only [e, Fin.sum_univ_three]
  ring

/-- On a shared face, the flows out of the two tetrahedra cancel. -/
lemma Sd_pair (H : Adm M v v') (h : M.Facts) {k i : ℕ} (hk : k < M.n) (hi : i < 4)
    (h0 : M.kind k i = 0) : Sd M v k i + Sd M v (M.nbr k i).1 (M.nbr k i).2 = 0 := by
  have F := (h hk).face i hi
  set k' := (M.nbr k i).1
  set i' := (M.nbr k i).2
  have e2 : Sd M v k' i' =
      -face (fld M v k') (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) :=
    Mesh.face_turned (F.nbr_turned h0)
  have e1 : Sd M v k i = face (fld M v k') (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) := by
    refine setIntegral_congr_fun DivTri.T0_meas fun t ht => ?_
    have hv := H.shared k hk i hi h0 t ht
    have hf := F.nbr_flux h0 t
    change v k _ = v k' _ at hv
    simp only [Mesh.on, dot, Mesh.ev_sub3] at hv hf
    simp only [dot, fld, hv]
    set w := fp (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) t
    linear_combination (v k' w) * hf
  rw [e1, e2]; ring

/-- What flows out of `ρ v` through a face, when it is not shared: 0 on a fixed face, and on a face
with a given inflow that inflow weighted by `v`. On a face that exchanges, it is kept. -/
noncomputable def rim (M : Mesh) (v : ℕ → P3 → ℝ) (x : ℕ × ℕ) : ℝ :=
  if M.kind x.1 x.2 = 3 then Sd M v x.1 x.2 else if M.kind x.1 x.2 = 1 then
    ∫ t in DivTri.T0, 2 * (M.inflow x.1 x.2 : ℝ) * v x.1 (M.on x.1 x.2 t) else 0

lemma Sd_edge (H : Adm M v v') (h : M.Facts) {k i : ℕ} (hk : k < M.n) (hi : i < 4)
    (h0 : M.kind k i ≠ 0) : Sd M v k i = rim M v (k, i) := by
  have F := (h hk).face i hi
  by_cases h3 : M.kind k i = 3
  · simp only [rim]; rw [ite_eq_left h3]
  simp only [rim]; rw [ite_eq_right h3]
  have hk12 : M.kind k i = 1 ∨ M.kind k i = 2 := by have := F.kind_le; omega
  rw [Sd, face, fi]
  rcases hk12 with h1 | h2
  · rw [ite_eq_left h1]
    refine setIntegral_congr_fun DivTri.T0_meas fun t _ => ?_
    have hf := F.ins h1 t
    simp only [Mesh.on, dot] at hf ⊢
    simp only [fld]
    set w := fp (pt (M.fP k i)) (pt (M.fQ k i)) (pt (M.fR k i)) t
    linear_combination (v k w) * hf
  · rw [ite_eq_right (by omega)]
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) DivTri.T0_meas fun t ht => ?_).trans
      (by simp)
    have h3 := H.fixed k hk i hi h2 t ht
    simp only [Mesh.on] at h3
    simp only [dot, fld, h3, mul_zero, zero_mul, add_zero]

/-- **The flows of `ρ v` through all the faces add up to those on the surface**: they cancel on
shared faces. -/
lemma faces_sum (H : Adm M v v') (h : M.Facts) :
    ∑ k ∈ Finset.range M.n, (Sd M v k 0 + Sd M v k 1 + Sd M v k 2 + Sd M v k 3) =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, rim M v x := by
  have e : ∑ k ∈ Finset.range M.n, (Sd M v k 0 + Sd M v k 1 + Sd M v k 2 + Sd M v k 3) =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, Sd M v x.1 x.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_range_succ]
  rw [e, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have mem : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 4, x.1 < M.n ∧ x.2 < 4 := by
    intro x hx; simpa using hx
  -- What is left of each face.
  set r : ℕ × ℕ → ℝ := fun x => Sd M v x.1 x.2 - rim M v x with hr
  have r0 : ∀ x : ℕ × ℕ, M.kind x.1 x.2 = 0 → r x = Sd M v x.1 x.2 := fun x h0 => by
    simp only [hr, rim]; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  have g1 : ∀ x ∈ Finset.range M.n ×ˢ Finset.range 4,
      r x + r (if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x) = 0 := by
    intro x hx
    obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (h hk).face x.2 hi
      rw [ite_eq_left h0, r0 x h0, r0 _ (F.nbr_kind h0)]
      exact H.Sd_pair h hk hi h0
    · have : r x = 0 := sub_eq_zero.2 (H.Sd_edge h hk hi h0)
      rw [ite_eq_right h0, this, add_zero]
  refine Finset.sum_involution (fun x _ => if M.kind x.1 x.2 = 0 then M.nbr x.1 x.2 else x)
    g1 (fun x hx hne heq => hne ?_) (fun x hx => ?_) (fun x hx => ?_)
  · have := g1 x hx
    rw [heq] at this
    linarith
  · obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (h hk).face x.2 hi
      rw [ite_eq_left h0]
      simpa using F.nbr_lt h0
    · rw [ite_eq_right h0]; exact hx
  · obtain ⟨hk, hi⟩ := mem x hx
    by_cases h0 : M.kind x.1 x.2 = 0
    · have F := (h hk).face x.2 hi
      simp only [ite_eq_left h0, F.nbr_kind h0, F.nbr_nbr h0, ite_true]
    · simp only [ite_eq_right h0]

/-- The mismatch on the faces that exchange, weighted by `v`. -/
noncomputable def faceWork (M : Mesh) (v : ℕ → P3 → ℝ) : ℝ :=
  ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, if M.kind x.1 x.2 = 3 then
    ∫ t in DivTri.T0, M.fmiss x.1 x.2 (M.on x.1 x.2 t) * v x.1 (M.on x.1 x.2 t) else 0

/-- On the surface, what is left of the weak form and of the divergence theorem is the mismatch on
the faces that exchange. -/
lemma rim_sum (H : Adm M v v') (S : Pre M) : M.inflowOf v - M.exch (fun _ => S.u) v -
    ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, rim M v x + M.exch S.e v = -faceWork M v := by
  rw [Mesh.inflowOf, Mesh.exch, Mesh.exch, faceWork, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  by_cases h3 : M.kind x.1 x.2 = 3
  · simp only [rim, h3, ite_true, or_true]
    have cu := S.cont x.1 hk
    have ce := S.e_cont hk
    have cv := H.cont x.1 hk
    have i1 := (M.int_on hi cv).const_mul (2 * (M.inflow x.1 x.2 : ℝ))
    have i2 := (M.int_on hi (cu.mul cv)).const_mul (2 * (M.h x.1 x.2 : ℝ))
    have i3 := (M.int_on hi (ce.mul cv)).const_mul (2 * (M.h x.1 x.2 : ℝ))
    have cm := (M.fmiss_cont x.1 x.2).continuousOn (s := M.T x.1)
    have i4 := M.int_on hi (cm.mul cv)
    simp only [Pi.mul_apply] at i2 i3 i4
    have e : Sd M v x.1 x.2 = ∫ t in DivTri.T0,
        (M.fmiss x.1 x.2 (M.on x.1 x.2 t) * v x.1 (M.on x.1 x.2 t) +
          2 * (M.inflow x.1 x.2 : ℝ) * v x.1 (M.on x.1 x.2 t) -
          2 * (M.h x.1 x.2 : ℝ) * (S.u (M.on x.1 x.2 t) * v x.1 (M.on x.1 x.2 t)) +
          2 * (M.h x.1 x.2 : ℝ) * (S.e x.1 (M.on x.1 x.2 t) * v x.1 (M.on x.1 x.2 t))) := by
      rw [Sd, face, fi]
      refine setIntegral_congr_fun DivTri.T0_meas fun t _ => ?_
      have hh : Poly3.ev (M.uh x.1) (M.on x.1 x.2 t) =
          S.u (M.on x.1 x.2 t) - S.e x.1 (M.on x.1 x.2 t) := by rw [Pre.e]; ring
      simp only [Mesh.fmiss, hh]
      simp only [Mesh.on, dot, fld]
      ring
    have a1 := i4.add i1
    have a2 := a1.sub i2
    simp only [Pi.add_def, Pi.sub_def] at a1 a2
    rw [e, integral_add a2 i3, integral_sub a1 i2, integral_add i4 i1]
    ring
  · simp only [rim, h3, ite_false, or_false]; ring

/-- The mismatch on the faces that exchange, weighted by `v`, is at most half of their share in the
bound plus half of their part of the energy of `v`. -/
lemma faceWork_le (H : Adm M v v') (h : M.Facts) : -faceWork M v ≤ (∑ k ∈ Finset.range M.n,
    ((M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 + M.faceShare k 3 : ℚ) : ℝ)) / 2 +
      M.exch v v / 2 := by
  have e1 : ∑ k ∈ Finset.range M.n,
      ((M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 + M.faceShare k 3 : ℚ) : ℝ) =
        ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, (M.faceShare x.1 x.2 : ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    simp [Finset.sum_range_succ]
  rw [e1, Mesh.exch, faceWork, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  rw [M.faceShare_eq]
  split_ifs with h3
  · have hp : (0 : ℝ) < M.h x.1 x.2 := ((h hk).face x.2 hi).h_pos h3
    have cv := H.cont x.1 hk
    have cm := (M.fmiss_cont x.1 x.2).continuousOn (s := M.T x.1)
    have i1 := (M.int_on hi (cm.pow 2)).div_const (2 * (M.h x.1 x.2 : ℝ))
    have i2 := (M.int_on hi (cv.mul cv)).const_mul (2 * (M.h x.1 x.2 : ℝ))
    have i3 := M.int_on hi (cm.mul cv)
    simp only [Pi.mul_apply, Pi.pow_apply] at i1 i2 i3
    rw [← integral_neg, ← integral_div, ← integral_div,
      ← integral_add (i1.div_const 2) (i2.div_const 2)]
    refine setIntegral_mono i3.neg ((i1.div_const 2).add (i2.div_const 2)) fun t => ?_
    set m := M.fmiss x.1 x.2 (M.on x.1 x.2 t)
    set y := v x.1 (M.on x.1 x.2 t)
    set H : ℝ := (M.h x.1 x.2 : ℝ)
    have : m ^ 2 / (2 * H) / 2 + 2 * H * (y * y) / 2 - -(m * y) =
        (m + 2 * H * y) ^ 2 / (4 * H) := by
      field_simp; ring
    have : 0 ≤ (m + 2 * H * y) ^ 2 / (4 * H) := by positivity
    linarith
  · simp

/-- The energy of a test function. -/
noncomputable def energy (M : Mesh) (v : ℕ → P3 → ℝ) (v' : ℕ → P3 → P3 →L[ℝ] ℝ) : ℝ :=
  (∑ k ∈ Finset.range M.n, ∫ w in M.T k,
    ((M.a k : ℝ) * ∑ j, v' k w (E j) ^ 2 + (M.c k : ℝ) * v k w ^ 2)) + M.exch v v

lemma int_energy (H : Adm M v v') {k : ℕ} (hk : k < M.n) :
    IntegrableOn (fun w => (M.a k : ℝ) * ∑ j, v' k w (E j) ^ 2 + (M.c k : ℝ) * v k w ^ 2)
      (M.T k) :=
  ((M.int_sum fun j => H.sq k hk j).const_mul _).add
    ((M.int_cont ((H.cont k hk).pow 2)).const_mul _)

/-- The product of two parts of slopes of finite energy has a finite integral. -/
lemma _root_.Englib.HyperTet.Mesh.int_prod2 (M : Mesh) {k : ℕ} {f g : P3 → ℝ}
    (hf : IntegrableOn f (M.T k)) (hf2 : IntegrableOn (fun z => f z ^ 2) (M.T k))
    (hg : IntegrableOn g (M.T k)) (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) :
    IntegrableOn (fun z => f z * g z) (M.T k) := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall
      fun z => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]

/-- The form of the model, applied to the error `u − u_h` and a test function `v`, on tetrahedron
`k`: `a ∇(u − u_h) · ∇v + c (u − u_h) v`. -/
noncomputable def form (S : Pre M) (v : ℕ → P3 → ℝ) (v' : ℕ → P3 → P3 →L[ℝ] ℝ) (k : ℕ)
    (w : P3) : ℝ :=
  (M.a k : ℝ) * ∑ j, S.ed k j w * v' k w (E j) + (M.c k : ℝ) * (S.e k w * v k w)

lemma int_form (H : Adm M v v') (S : Pre M) {k : ℕ} (hk : k < M.n) :
    IntegrableOn (form S v v' k) (M.T k) :=
  ((M.int_sum fun j => M.int_prod2 (S.int_ed hk j) (S.int_ed2 hk j) (H.int k hk j)
    (H.sq k hk j)).const_mul _).add
      ((M.int_cont ((S.e_cont hk).mul (H.cont k hk))).const_mul _)

/-- **The form of the error and a test function `v`** is at most half of the bound `η²`, plus half
of the energy of `v`, plus what is missing in the weak form with `v`. -/
theorem form_le (H : Adm M v v') (S : Pre M) (h : M.Facts) :
    (∑ k ∈ Finset.range M.n, ∫ w in M.T k, form S v v' k w) + M.exch S.e v ≤
      M.eta2 / 2 + energy M v v' / 2 + S.defect v v' := by
  -- The parts, per tetrahedron.
  set W : ℕ → P3 → ℝ := fun k w =>
    (M.a k : ℝ) * ∑ j, S.u' w (E j) * v' k w (E j) + (M.c k : ℝ) * S.u w * v k w
  set D : ℕ → P3 → ℝ := fun k w =>
    (∑ j, Poly3.ev (der j (M.r k j)) w) * v k w + ∑ j, Poly3.ev (M.r k j) w * v' k w (E j)
  set τ : ℕ → P3 → ℝ := fun k w => ∑ j, v' k w (E j) * Poly3.ev (M.t k j) w
  set En : ℕ → P3 → ℝ := fun k w =>
    (M.a k : ℝ) * ∑ j, v' k w (E j) ^ 2 + (M.c k : ℝ) * v k w ^ 2
  set fe : ℕ → P3 → ℝ := fun k w =>
    Poly3.ev (M.f k) w * v k w + ∑ j, Poly3.ev (M.l k j) w * v' k w (E j)
  have t_ev : ∀ k j w, Poly3.ev (M.t k j) w =
      Poly3.ev (M.s k j) w - (M.a k : ℝ) * Poly3.ev (der j (M.uh k)) w := by
    intro k j w; rw [Mesh.t, Mesh.ev_sub3, Poly3.ev_smul]
  -- Integrability.
  have iF : ∀ k < M.n, IntegrableOn (form S v v' k) (M.T k) := fun k hk => H.int_form S hk
  have iEn : ∀ k < M.n, IntegrableOn (En k) (M.T k) := fun k hk => H.int_energy hk
  have iτ : ∀ k < M.n, IntegrableOn (τ k) (M.T k) := fun k hk =>
    M.int_sum fun j => M.int_mul (H.int k hk j) _
  have iD : ∀ k < M.n, IntegrableOn (D k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((H.cont k hk).mul
      (continuous_finsetSum Finset.univ fun j _ =>
        Poly3.continuous_ev (der j (M.r k j))).continuousOn)
    have h2 := M.int_sum fun j => M.int_mul (H.int k hk j) (M.r k j)
    refine IntegrableOn.congr_fun (h1.add h2) (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, D, Fin.sum_univ_three]; ring
  have ife : ∀ k < M.n, IntegrableOn (fe k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((H.cont k hk).mul (Poly3.continuous_ev (M.f k)).continuousOn)
    have h2 := M.int_sum fun j => M.int_mul (H.int k hk j) (M.l k j)
    refine IntegrableOn.congr_fun (h1.add h2) (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, fe, Fin.sum_univ_three]; ring
  have iq : ∀ k, IntegrableOn (M.missq k) (M.T k) := fun k => M.int_cont (M.missq_cont k)
  -- The identity `form = (W − f v) − D + τ`, from the balance.
  have ident : ∀ k < M.n, ∀ w, form S v v' k w = (W k w - fe k w) - D k w + τ k w := by
    intro k hk w
    have hb := (h hk).bal w
    simp only [form, W, fe, D, τ, t_ev, Mesh.ev_r, Pre.ed, Pre.e, Fin.sum_univ_three] at hb ⊢
    linear_combination (v k w) * hb
  have iW : ∀ k < M.n, IntegrableOn (W k) (M.T k) := fun k hk => by
    refine IntegrableOn.congr_fun ((((iF k hk).add (iD k hk)).sub (iτ k hk)).add (ife k hk))
      (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.sub_apply, ident k hk w]; ring
  have hD : ∑ k ∈ Finset.range M.n, ∫ w in M.T k, D k w =
      ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, rim M v x := by
    rw [← H.faces_sum h]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact H.div_k (Finset.mem_range.1 hk) (h (Finset.mem_range.1 hk))
  have hWf : ∑ k ∈ Finset.range M.n, ((∫ w in M.T k, W k w) - ∫ w in M.T k, fe k w) =
      M.inflowOf v - M.exch (fun _ => S.u) v + S.defect v v' := by
    rw [Finset.sum_sub_distrib, Pre.defect]
    simp only [W, fe]
    ring
  have hE : (∑ k ∈ Finset.range M.n, ∫ w in M.T k, form S v v' k w) + M.exch S.e v =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k, τ k w) - faceWork M v + S.defect v v' := by
    have : ∀ k ∈ Finset.range M.n, ∫ w in M.T k, form S v v' k w =
        ((∫ w in M.T k, W k w) - ∫ w in M.T k, fe k w) - (∫ w in M.T k, D k w) +
          ∫ w in M.T k, τ k w := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h0 : IntegrableOn (fun w => W k w - fe k w) (M.T k) := (iW k hk).sub (ife k hk)
      have h1 : IntegrableOn (fun w => W k w - fe k w - D k w) (M.T k) := h0.sub (iD k hk)
      calc ∫ w in M.T k, form S v v' k w = ∫ w in M.T k, ((W k w - fe k w - D k w) + τ k w) :=
            setIntegral_congr_fun (M.T_meas k) fun w _ => ident k hk w
        _ = (∫ w in M.T k, (W k w - fe k w - D k w)) + ∫ w in M.T k, τ k w :=
            integral_add h1 (iτ k hk)
        _ = ((∫ w in M.T k, (W k w - fe k w)) - ∫ w in M.T k, D k w) + ∫ w in M.T k, τ k w := by
            rw [integral_sub h0 (iD k hk)]
        _ = _ := by rw [integral_sub (iW k hk) (ife k hk)]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hWf, hD]
    linarith [H.rim_sum S]
  -- Each `τ` is at most half of `q` plus half of the energy density.
  have hτ : ∀ k < M.n, ∫ w in M.T k, τ k w ≤
      (∫ w in M.T k, M.missq k w) / 2 + (∫ w in M.T k, En k w) / 2 := by
    intro k hk
    have F := h hk
    rw [← integral_div, ← integral_div,
      ← integral_add ((iq k).div_const 2) ((iEn k hk).div_const 2)]
    refine setIntegral_mono (iτ k hk) (((iq k).div_const 2).add ((iEn k hk).div_const 2))
      fun w => ?_
    have hq : M.missq k w = 1 / (M.a k : ℝ) * ∑ j, Poly3.ev (M.t k j) w ^ 2 := rfl
    have ha := F.a_pos
    have hc := F.c_nonneg
    set A : ℝ := (M.a k : ℝ)
    have key : 1 / A * (∑ j, Poly3.ev (M.t k j) w ^ 2) / 2 + (A * ∑ j, v' k w (E j) ^ 2 +
        (M.c k : ℝ) * v k w ^ 2) / 2 - ∑ j, v' k w (E j) * Poly3.ev (M.t k j) w =
        (∑ j, (Poly3.ev (M.t k j) w - A * v' k w (E j)) ^ 2) / (2 * A) +
          (M.c k : ℝ) * v k w ^ 2 / 2 := by
      simp only [Fin.sum_univ_three]
      field_simp; ring
    have pos : 0 ≤ (∑ j, (Poly3.ev (M.t k j) w - A * v' k w (E j)) ^ 2) / (2 * A) +
        (M.c k : ℝ) * v k w ^ 2 / 2 :=
      add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        (div_nonneg (mul_nonneg hc (sq_nonneg _)) zero_le_two)
    simp only [τ, En, hq]
    linarith
  -- The bound, computed with fractions.
  have hη : (M.eta2 : ℝ) = (∑ k ∈ Finset.range M.n, ∫ w in M.T k, M.missq k w) +
      ∑ k ∈ Finset.range M.n,
        ((M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 + M.faceShare k 3 : ℚ) : ℝ) := by
    rw [Mesh.eta2, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← M.share_eq (h (Finset.mem_range.1 hk)), ← Rat.cast_add]; rfl
  have hsum := Finset.sum_le_sum fun k hk => hτ k (Finset.mem_range.1 hk)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum
  have hS : energy M v v' = (∑ k ∈ Finset.range M.n, ∫ w in M.T k, En k w) + M.exch v v := rfl
  have hF := H.faceWork_le h
  rw [hE]
  linarith

end Adm

namespace Pre

variable {M : Mesh} (S : Pre M)

/-- What is missing in the weak form of the model, tested with the error `u − u_h` itself. -/
noncomputable def defectE : ℝ :=
  S.defect (fun k => S.e k) (fun k w => S.u' w - dP (M.uh k) w)

/-- **The error in energy of any function of the right kind** is at most `η²` plus twice what is
missing in its weak form, tested with the error. -/
theorem energy_le_add (h : M.ok = true) : S.energy ≤ M.eta2 + 2 * S.defectE := by
  have hF := M.allFacts h
  have H := S.adm_e hF
  have w1 : ∀ k w j, (S.u' w - dP (M.uh k) w) (E j) = S.ed k j w := by
    intro k w j; simp only [sub_apply, Mesh.dP_der, Pre.ed]
  have := H.form_le S hF
  simp only [Adm.form, Adm.energy, w1, ← pow_two] at this
  rw [Pre.energy, defectE]
  linarith

end Pre

namespace Sol

variable {M : Mesh} (S : Sol M)

/-- **The error in energy is at most `η²`**: if the checks pass (`ok`), then for the true
solution `u`, whatever it is, `Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ eta2`, with the exchange on
the surface counted in both (`energy`, `eta2`). -/
theorem energy_le (h : M.ok = true) : S.energy ≤ M.eta2 := by
  have hd : S.defectE = 0 := sub_eq_zero.2 (S.weak _ _ (S.adm_e (M.allFacts h)))
  have := S.toPre.energy_le_add h
  rwa [hd, mul_zero, add_zero] at this

end Sol

end HyperTet

end Englib
