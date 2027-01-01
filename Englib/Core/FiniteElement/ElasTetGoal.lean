/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.ElasTetGoal.Defs
public import Englib.Core.FiniteElement.ElasTet

/-!
# A proved range for a quantity of interest in 3D elasticity on tetrahedra

The energy bound (`ElasTet.Sol.energy_le`) is about the whole solid. A designer asks for one number:
how far a loaded face moves on average, or the average stress in a small volume. Such a number is
`Q(u) = Σ ∫ (w_b · u + w_l · ε(u)) + Σ (w_t · the average of u on a loaded face)`.
With `w_l = C w`, the second term is the average of the stress `C ε(u)` with the weights `w`.

With the solution `z` of a second problem, the *dual* problem, whose load is `Q`, on the same mesh
and held at 0 where the displacement is fixed, the error of `Q` splits into a part that is computed
exactly and a part that is at most the product of the two energy errors. So `Q(u)` lies within
`t · t_z` of a fraction the checker computes (`goal_near`).

## Main definitions

* `ElasTet.Mesh.withDual`: the dual problem. `ElasTet.Mesh.goalEst`: the estimate.
* `ElasTet.Sol.goal`: the quantity of interest of the true displacement.

## Main statements

* `ElasTet.Sol.goal_near`: **the quantity of interest is within `t · t_z` of the estimate**.

## Summary

- Contents: quantities of interest for 3D elasticity on tetrahedra
- Results: **the average displacement of a loaded face, or an average stress, lies in a proved
  range**, whatever the true displacement

## Field

400507 (Structural engineering).

## Tags

finite elements, elasticity, quantity of interest, dual problem, error bound, tetrahedra
-/

@[expose] public section

open Set MeasureTheory ContinuousLinearMap Matrix

namespace Englib

open DivTet

open PolyTet (pt ev_onFace integral_mul integral_ref)

namespace ElasTet

open HyperTet (fc Poly)
open ElasBrick (ua strain work dP dP_ua)
open ElasBrick.Sol (work_eq)

/-! ### The work as a symmetric bilinear form -/

lemma work_sub_left (C : Fin 6 → Fin 6 → ℚ) (a b η : Fin 6 → ℝ) :
    work C (fun i => a i - b i) η = work C a η - work C b η := by
  simp only [work_eq, mul_sub, Finset.sum_sub_distrib]

lemma work_sub_right (C : Fin 6 → Fin 6 → ℚ) (ε a b : Fin 6 → ℝ) :
    work C ε (fun i => a i - b i) = work C ε a - work C ε b := by
  simp only [work_eq, sub_mul, Finset.sum_sub_distrib]

/-- The work is symmetric when the compliance is symmetric and the inverse of the stiffness. -/
lemma work_symm {C : Fin 6 → Fin 6 → ℚ} {S : Matrix (Fin 6) (Fin 6) ℝ}
    (hSC : S * (MatQ.asMat C).map Rat.cast = 1) (hT : Sᵀ = S) (ε η : Fin 6 → ℝ) :
    work C ε η = work C η ε := by
  set K : Matrix (Fin 6) (Fin 6) ℝ := (MatQ.asMat C).map Rat.cast
  have h : ∀ x : Fin 6 → ℝ, S *ᵥ (K *ᵥ x) = x := fun x => by rw [mulVec_mulVec, hSC, one_mulVec]
  have h' : ∀ x : Fin 6 → ℝ, (K *ᵥ x) ᵥ* S = x := fun x => by
    conv_lhs => rw [← hT, vecMul_transpose]
    exact h x
  change η ⬝ᵥ (K *ᵥ ε) = ε ⬝ᵥ (K *ᵥ η)
  calc η ⬝ᵥ (K *ᵥ ε) = ((K *ᵥ η) ᵥ* S) ⬝ᵥ (K *ᵥ ε) := by rw [h']
    _ = (K *ᵥ η) ⬝ᵥ (S *ᵥ (K *ᵥ ε)) := (dotProduct_mulVec _ _ _).symm
    _ = ε ⬝ᵥ (K *ᵥ η) := by rw [h, dotProduct_comm]

/-- The work of a strain on itself is at least 0. -/
lemma work_nonneg {C : Fin 6 → Fin 6 → ℚ} {S : Matrix (Fin 6) (Fin 6) ℝ}
    (hSC : S * (MatQ.asMat C).map Rat.cast = 1) (hS : ∀ x, 0 ≤ quadForm S x) (ε : Fin 6 → ℝ) :
    0 ≤ work C ε ε := by
  set K : Matrix (Fin 6) (Fin 6) ℝ := (MatQ.asMat C).map Rat.cast
  have h := hS (K *ᵥ ε)
  have e : quadForm S (K *ᵥ ε) = ε ⬝ᵥ (K *ᵥ ε) := by
    rw [quadForm, mulVec_mulVec, hSC, one_mulVec, dotProduct_comm]
  change 0 ≤ ε ⬝ᵥ (K *ᵥ ε)
  rwa [e] at h

/-- The cross term of two strains is at most a weighted mean of their energies. -/
lemma cross_le {C : Fin 6 → Fin 6 → ℚ} {S : Matrix (Fin 6) (Fin 6) ℝ}
    (hSC : S * (MatQ.asMat C).map Rat.cast = 1) (hT : Sᵀ = S) (hS : ∀ x, 0 ≤ quadForm S x)
    {lam : ℝ} (hl : 0 < lam) (p q : Fin 6 → ℝ) :
    |work C q p| ≤ (lam * work C p p + work C q q / lam) / 2 := by
  have hsy := work_symm hSC hT p q
  have ex : ∀ s : ℝ, work C (fun i => lam * p i + s * q i) (fun i => lam * p i + s * q i) =
      lam ^ 2 * work C p p + s * lam * (work C p q + work C q p) + s ^ 2 * work C q q := by
    intro s
    simp only [work_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 := work_nonneg hSC hS fun i => lam * p i + 1 * q i
  have h2 := work_nonneg hSC hS fun i => lam * p i + (-1) * q i
  rw [ex, hsy] at h1 h2
  have hl0 : lam ≠ 0 := hl.ne'
  have e : (lam * work C p p + work C q q / lam) / 2 =
      (lam ^ 2 * work C p p + work C q q) / (2 * lam) := by field_simp
  have h3 : -(lam ^ 2 * work C p p + work C q q) ≤ work C q p * (2 * lam) := by linarith
  have h4 : work C q p * (2 * lam) ≤ lam ^ 2 * work C p p + work C q q := by linarith
  have h2l : 0 < 2 * lam := by positivity
  rw [e, abs_le, ← neg_div]
  exact ⟨(div_le_iff₀ h2l).2 h3, (le_div_iff₀ h2l).2 h4⟩

namespace Mesh

variable (M : Mesh)

/-- A sum over `List.range` is a sum over `Finset.range`. -/
lemma list_sum (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

/-- **The estimate** of the quantity of interest, computed with fractions. -/
def goalEst (D : Mesh) : ℚ := ∑ k ∈ Finset.range M.n, M.goalTet D k

/-- The checker's estimate rounded down is at most `goalEst`. -/
theorem goalDownPar_le (D : Mesh) : M.goalDownPar D ≤ M.goalEst D := by
  simp only [goalDownPar, near_eq, Par.sum_range]
  exact Finset.sum_le_sum fun k _ => HyperTri.Mesh.downBits_le _

/-- The checker's estimate rounded up is at least `goalEst`. -/
theorem le_goalUpPar (D : Mesh) : M.goalEst D ≤ M.goalUpPar D := by
  simp only [goalUpPar, near_eq, Par.sum_range]
  exact Finset.sum_le_sum fun k _ => HyperTri.Mesh.le_upBits _

/-- The strain of the finite element displacement at a point. -/
noncomputable def epsR (k : ℕ) (z : P3) : Fin 6 → ℝ := fun i => Poly3.ev (M.eps k i) z

/-- The load of the problem `D` on a displacement `v` with strain `ε`, at a point. -/
noncomputable def loadR (D : Mesh) (k : ℕ) (v : ℕ → ℝ) (ε : Fin 6 → ℝ) (z : P3) : ℝ :=
  (∑ a ∈ Finset.range 3, Poly3.ev (D.b k a) z * v a) + ∑ i : Fin 6, Poly3.ev (D.l k i) z * ε i

/-- The integrand of `inOn`. -/
noncomputable def inR (D : Mesh) (k : ℕ) (z : P3) : ℝ :=
  loadR D k (fun a => Poly3.ev (M.u k a) z) (M.epsR k z) z +
    loadR M k (fun a => Poly3.ev (D.u k a) z) (D.epsR k z) z -
    work (M.Ck k) (D.epsR k z) (M.epsR k z)

lemma int_pp (k : ℕ) (p r : Poly) :
    IntegrableOn (fun z => Poly3.ev p z * Poly3.ev r z) (M.T k) :=
  M.int_cont ((Poly3.continuous_ev p).mul (Poly3.continuous_ev r)).continuousOn

lemma mulOn_eq {k : ℕ} (hF : M.TetFacts k) (p r : Poly) :
    (M.mulOn k p r : ℝ) = ∫ z in M.T k, Poly3.ev p z * Poly3.ev r z :=
  (integral_mul p r hF.J_pos).symm

lemma dotOn_eq {k : ℕ} (hF : M.TetFacts k) (m : ℕ) (v w : ℕ → Poly) : (M.dotOn k m v w : ℝ) =
    ∫ z in M.T k, ∑ i ∈ Finset.range m, Poly3.ev (v i) z * Poly3.ev (w i) z := by
  rw [integral_finsetSum _ fun i _ => M.int_pp k _ _, dotOn, foldr_sum, list_sum]
  push_cast
  simp only [M.mulOn_eq hF]

/-- `inOn` is the integral of `inR`. -/
lemma inOn_eq (D : Mesh) {k : ℕ} (hF : M.TetFacts k) :
    IntegrableOn (M.inR D k) (M.T k) ∧ (M.inOn D k : ℝ) = ∫ z in M.T k, M.inR D k z := by
  have s : ∀ m (v w : ℕ → Poly), IntegrableOn
      (fun z => ∑ i ∈ Finset.range m, Poly3.ev (v i) z * Poly3.ev (w i) z) (M.T k) :=
    fun m v w => integrable_finsetSum _ fun i _ => M.int_pp k _ _
  have sC : IntegrableOn (fun z => ∑ v : Fin 6, Poly3.ev (M.eps k v) z *
      Poly3.ev (comb (M.C (M.mat k) v) (D.eps k)) z) (M.T k) :=
    integrable_finsetSum _ fun i _ => M.int_pp k _ _
  have a1 := (s 3 (D.b k) (M.u k)).add (s 6 (D.l k) (M.eps k))
  have a2 := (s 3 (M.b k) (D.u k)).add (s 6 (M.l k) (D.eps k))
  simp only [Pi.add_def] at a1 a2
  have a3 := a1.add a2
  simp only [Pi.add_def] at a3
  have e : M.inR D k = fun z =>
      ((∑ i ∈ Finset.range 3, Poly3.ev (D.b k i) z * Poly3.ev (M.u k i) z) +
        (∑ i ∈ Finset.range 6, Poly3.ev (D.l k i) z * Poly3.ev (M.eps k i) z) +
      ((∑ i ∈ Finset.range 3, Poly3.ev (M.b k i) z * Poly3.ev (D.u k i) z) +
        ∑ i ∈ Finset.range 6, Poly3.ev (M.l k i) z * Poly3.ev (D.eps k i) z)) -
      ∑ v : Fin 6, Poly3.ev (M.eps k v) z * Poly3.ev (comb (M.C (M.mat k) v) (D.eps k)) z := by
    funext z
    simp only [inR, loadR, epsR, work_eq, ev_comb, Finset.mul_sum, Ck, ← Fin.sum_univ_eq_sum_range
      (fun i => Poly3.ev (D.l k i) z * Poly3.ev (M.eps k i) z) 6, ← Fin.sum_univ_eq_sum_range
      (fun i => Poly3.ev (M.l k i) z * Poly3.ev (D.eps k i) z) 6]
  rw [e]
  refine ⟨a3.sub sC, ?_⟩
  rw [integral_sub a3 sC, integral_add a1 a2, integral_add (s 3 _ _) (s 6 _ _),
    integral_add (s 3 _ _) (s 6 _ _), integral_finsetSum _ fun (v : Fin 6) _ => M.int_pp k _ _]
  simp only [inOn, Par.near6_eq, foldr_sum, ← Fin.sum_univ_def]
  push_cast
  simp only [M.dotOn_eq hF, M.mulOn_eq hF]

/-- `faceLoad` is one term of `forces`, for a polynomial. -/
lemma faceLoad_eq (D : Mesh) (v : Poly) (k i a : ℕ) : (M.faceLoad D v k i a : ℝ) =
    if M.kind k i = 0 ∨ M.fix k i a = true then 0 else
      ∫ t in DivTri.T0, 2 * (D.t k i a : ℝ) * Poly3.ev v (M.on k i t) := by
  unfold faceLoad
  split_ifs
  · simp
  · push_cast
    rw [← integral_ref, ← integral_const_mul]
    simp only [ev_onFace, on]

/-- The sum of `facesLoad` is `forces`, for a mesh `D` with the same shape. -/
lemma forces_poly {D : Mesh} (hn : D.n = M.n) (hk : D.kind = M.kind) (hx : D.fix = M.fix)
    (hp : D.p = M.p) (v : ℕ → ℕ → Poly) :
    D.forces (fun k a => Poly3.ev (v k a)) =
      ∑ k ∈ Finset.range M.n, (M.facesLoad D (v k) k : ℝ) := by
  have ho : D.on = M.on := by funext k i t; simp only [on, fP, fQ, fR, hp]
  have e : ∀ k, (M.facesLoad D (v k) k : ℝ) = ∑ a ∈ Finset.range 3, ∑ i ∈ Finset.range 4,
      (M.faceLoad D (v k a) k i a : ℝ) := by
    intro k
    rw [facesLoad, foldr_sum, list_sum]
    push_cast
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [e, forces, hn]
  rw [Finset.sum_comm (s := Finset.range M.n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]
  simp only [faceLoad_eq, hk, hx, ho]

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

/-- `forces` of a difference, for functions continuous on each tetrahedron. -/
lemma forces_sub {v w : ℕ → ℕ → P3 → ℝ} (hv : ∀ k < M.n, ∀ a < 3, ContinuousOn (v k a) (M.T k))
    (hw : ∀ k < M.n, ∀ a < 3, ContinuousOn (w k a) (M.T k)) :
    M.forces (fun k a z => v k a z - w k a z) = M.forces v - M.forces w := by
  rw [forces, forces, forces, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha := Finset.mem_range.1 ha
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  split_ifs
  · simp
  · have i : ∀ {u : ℕ → ℕ → P3 → ℝ}, (∀ k < M.n, ∀ a < 3, ContinuousOn (u k a) (M.T k)) →
        IntegrableOn (fun t => 2 * (M.t x.1 x.2 a : ℝ) * u x.1 a (M.on x.1 x.2 t)) DivTri.T0 :=
      fun hu => (fi_int (hu _ hk a ha) fun t ht => M.on_mem hi ht).const_mul _
    rw [← integral_sub (i hv) (i hw)]
    refine setIntegral_congr_fun DivTri.T0_meas fun t _ => ?_
    ring

end Mesh

namespace Sol

variable {M : Mesh}

/-- The strain of the true displacement. -/
noncomputable def str (S : Sol M) (z : P3) : Fin 6 → ℝ := fun i => strain (fun a => S.u' a z) i

/-- The quantity of interest for the true displacement:
`Σ ∫ (w_b · u + w_l · ε(u)) + Σ (w_t · the average of u on a loaded face)`, with the weights of the
dual problem `D`. -/
noncomputable def goal (S : Sol M) (D : Mesh) : ℝ :=
  (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Mesh.loadR D k (fun a => S.u a z) (S.str z) z) +
    D.forces fun _ => S.u

/-- The strain of the error is the true strain minus that of `u_h`. -/
lemma ε_sub (S : Sol M) (k : ℕ) (z : P3) : S.ε k z = fun i => S.str z i - M.epsR k z i := by
  funext i
  simp only [ε, str, Mesh.epsR, Mesh.ev_eps, strain, d, sub_apply]
  split_ifs <;> ring

/-- Each part of the true strain: finite integral and finite energy. -/
lemma str_int (S : Sol M) {k : ℕ} (hk : k < M.n) (i : Fin 6) :
    IntegrableOn (fun z => S.str z i) (M.T k) ∧
      IntegrableOn (fun z => S.str z i ^ 2) (M.T k) := by
  have hp : IntegrableOn (fun z => -Poly3.ev (M.eps k i) z) (M.T k) := (M.int_poly k _).neg
  have h1 : IntegrableOn (fun z => S.ε k z i) (M.T k) := (S.ε_int hk i).1
  have h2 : IntegrableOn (fun z => S.ε k z i ^ 2) (M.T k) := (S.ε_int hk i).2
  have e : ∀ z, S.str z i = S.ε k z i + M.epsR k z i := fun z => by rw [S.ε_sub]; ring
  have q1 : IntegrableOn (fun z => M.epsR k z i) (M.T k) := M.int_poly k _
  have q2 : IntegrableOn (fun z => M.epsR k z i ^ 2) (M.T k) :=
    M.int_cont ((Poly3.continuous_ev _).pow 2).continuousOn
  simp only [e]
  exact ⟨h1.add q1, M.int_sq_add h1 q1 h2 q2⟩

/-- The work of two strains of finite energy has a finite integral. -/
lemma int_work2 {k : ℕ} {C : Fin 6 → Fin 6 → ℚ} {p q : P3 → Fin 6 → ℝ}
    (hp : ∀ i, IntegrableOn (fun z => p z i) (M.T k) ∧ IntegrableOn (fun z => p z i ^ 2) (M.T k))
    (hq : ∀ i, IntegrableOn (fun z => q z i) (M.T k) ∧ IntegrableOn (fun z => q z i ^ 2) (M.T k)) :
    IntegrableOn (fun z => work C (p z) (q z)) (M.T k) := by
  simp only [work_eq]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := (M.int_mul2 (hq i).1 (hp j).1 (hq i).2 (hp j).2).const_mul (C i j : ℝ)
  refine IntegrableOn.congr_fun h (fun z _ => ?_) (M.T_meas k)
  ring

/-- The load of a problem on a displacement continuous on the tetrahedron, whose strain has a
finite integral, has a finite integral. -/
lemma int_loadR (D : Mesh) {k : ℕ} {v : ℕ → P3 → ℝ} {p : P3 → Fin 6 → ℝ}
    (hv : ∀ a < 3, ContinuousOn (v a) (M.T k)) (hp : ∀ i, IntegrableOn (fun z => p z i) (M.T k)) :
    IntegrableOn (fun z => Mesh.loadR D k (fun a => v a z) (p z) z) (M.T k) := by
  have h1 := M.int_cont (continuousOn_finsetSum (Finset.range 3) fun a ha =>
    (Poly3.continuous_ev (D.b k a)).continuousOn.mul (hv a (Finset.mem_range.1 ha)))
  have h2 : IntegrableOn (fun z => ∑ i : Fin 6, Poly3.ev (D.l k i) z * p z i) (M.T k) :=
    integrable_finsetSum _ fun i _ => by
      refine (M.int_mul (hp i) (D.l k i)).congr_fun (fun z _ => ?_) (M.T_meas k)
      ring
  exact h1.add h2

variable (S : Sol M) {wb wl zh ds : ℕ → ℕ → Poly} {wt : ℕ → ℕ → ℕ → ℚ}

/-- **The quantity of interest is within `t · t_z` of `goalEst`**: if the problem and its dual
pass the checks, with `η² ≤ t²` and `η_z² ≤ t_z²`, then for the true displacements `u` and `z`,
whatever they are, `|Q(u) − goalEst| ≤ t · t_z`. -/
theorem goal_near (h : M.ok = true) (hd : (M.withDual wb wl wt zh ds).ok = true)
    (Z : Sol (M.withDual wb wl wt zh ds)) {t tz : ℚ} (ht : 0 < t) (htz : 0 < tz)
    (bu : M.eta2 ≤ t ^ 2) (bz : (M.withDual wb wl wt zh ds).eta2 ≤ tz ^ 2) :
    |S.goal (M.withDual wb wl wt zh ds) - (M.goalEst (M.withDual wb wl wt zh ds) : ℝ)| ≤
      (t : ℝ) * tz := by
  set D := M.withDual wb wl wt zh ds with hD
  -- Names for the pieces, per tetrahedron.
  set Lu : ℕ → P3 → ℝ := fun k z => Mesh.loadR D k (fun a => S.u a z) (S.str z) z
  set Le : ℕ → P3 → ℝ := fun k z => Mesh.loadR D k (fun a => S.e k a z) (S.ε k z) z
  set Bze : ℕ → P3 → ℝ := fun k z => work (M.Ck k) (Z.str z) (S.ε k z)
  set Buz : ℕ → P3 → ℝ := fun k z => work (M.Ck k) (S.str z) (D.epsR k z)
  set Fz : ℕ → P3 → ℝ := fun k z =>
    Mesh.loadR M k (fun a => Poly3.ev (zh k a) z) (D.epsR k z) z
  set Bee : ℕ → P3 → ℝ := fun k z => work (M.Ck k) (Z.ε k z) (S.ε k z)
  -- 1. The dual weak form, tested with `e = u − u_h`.
  have admD : Adm D (fun k a => S.e k a) (fun k a => S.d k a) := by
    refine ⟨fun k hk a ha => S.e_cont hk ha, fun k hk a ha w hw => S.e_diff hk ha hw,
      fun k hk a ha j hj => (S.parts hk ha hj).1, fun k hk a ha j hj => (S.parts hk ha hj).2,
      ?_, ?_⟩
    · intro k hk i hi h0 a ha t _
      have := (((M.facts h hk).face i hi).part a ha).nbr_u h0 t
      change S.e k a (M.on k i t) = S.e (M.nbr k i).1 a (M.on k i t)
      simp only [e, this]
    · intro k hk i hi h0 a ha hf t ht
      change S.e k a (M.on k i t) = 0
      simp only [e, S.fixed k hk i hi h0 a ha hf t ht,
        (((M.facts h hk).face i hi).part a ha).fixed h0 hf t, sub_self]
  have wD : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bze k z =
      (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Le k z) + D.forces S.e := Z.weak _ _ admD
  -- 2. The weak form of the problem, tested with `z_h`.
  have strz : ∀ k z, (fun i : Fin 6 => strain (fun a => dP (zh k a) z) i) = D.epsR k z := by
    intro k z; funext i; exact (D.ev_eps k i z).symm
  have cd : ∀ (p : Poly) (j : ℕ), Continuous fun z => dP p z (ua j) := fun p j => by
    simp only [dP_ua]; exact Poly3.continuous_ev _
  have admP : Adm M (fun k a => Poly3.ev (zh k a)) (fun k a z => dP (zh k a) z) := by
    refine ⟨fun k _ a _ => (Poly3.continuous_ev _).continuousOn,
      fun k _ a _ z _ => ElasBrick.hasFDerivAt_dP _ z,
      fun k _ a _ j _ => M.int_cont (cd _ j).continuousOn,
      fun k _ a _ j _ => M.int_cont ((cd _ j).pow 2).continuousOn, ?_, ?_⟩
    · intro k hk i hi h0 a ha t _
      exact (((D.facts hd hk).face i hi).part a ha).nbr_u h0 t
    · intro k hk i hi h0 a ha hf t _
      exact ((((D.facts hd hk).face i hi).part a ha).fixed h0 hf t).trans
        (show Poly3.ev ([] : Poly) (M.on k i t) = 0 by simp [Poly3.ev])
  have wP : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Buz k z =
      (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Fz k z) +
        M.forces (fun k a => Poly3.ev (zh k a)) := by
    have := S.weak _ _ admP
    have st : ∀ k z (i : Fin 6), strain (fun a => dP (zh k a) z) i = D.epsR k z i :=
      fun k z i => congrFun (strz k z) i
    simp only [st] at this
    exact this
  -- 3. Integrability of the pieces.
  have εS := fun k (hk : k < M.n) (i : Fin 6) => S.ε_int hk i
  have εZ := fun k (hk : k < M.n) (i : Fin 6) => Z.ε_int (k := k) hk i
  have pD : ∀ k (i : Fin 6), IntegrableOn (fun z => D.epsR k z i) (M.T k) ∧
      IntegrableOn (fun z => D.epsR k z i ^ 2) (M.T k) := fun k i =>
    ⟨M.int_poly k _, M.int_cont ((Poly3.continuous_ev _).pow 2).continuousOn⟩
  have iBee : ∀ k < M.n, IntegrableOn (Bee k) (M.T k) := fun k hk => int_work2 (εZ k hk) (εS k hk)
  have iBze : ∀ k < M.n, IntegrableOn (Bze k) (M.T k) := fun k hk =>
    int_work2 (fun i => Z.str_int (k := k) hk i) (εS k hk)
  have iLe : ∀ k < M.n, IntegrableOn (Le k) (M.T k) := fun k hk =>
    int_loadR D (fun a ha => S.e_cont hk ha) fun i => (εS k hk i).1
  have iBuz : ∀ k < M.n, IntegrableOn (Buz k) (M.T k) := fun k hk =>
    int_work2 (fun i => S.str_int hk i) (pD k)
  have iFz : ∀ k, IntegrableOn (Fz k) (M.T k) := fun k =>
    int_loadR M (fun a _ => (Poly3.continuous_ev _).continuousOn) fun i => (pD k i).1
  have iLu : ∀ k < M.n, IntegrableOn (Lu k) (M.T k) := fun k hk =>
    int_loadR D (fun a ha => S.cont k hk a ha) fun i => (S.str_int hk i).1
  -- 4. Per tetrahedron: `∫ Lu − inOn = ∫ Bee − (∫ Bze − ∫ Le) + (∫ Buz − ∫ Fz)`.
  have per : ∀ k < M.n, (∫ z in M.T k, Lu k z) - (M.inOn D k : ℝ) =
      (∫ z in M.T k, Bee k z) - ((∫ z in M.T k, Bze k z) - ∫ z in M.T k, Le k z) +
        ((∫ z in M.T k, Buz k z) - ∫ z in M.T k, Fz k z) := by
    intro k hk
    have a2 : IntegrableOn (fun z => Bze k z - Le k z) (M.T k) := (iBze k hk).sub (iLe k hk)
    have a3 : IntegrableOn (fun z => Buz k z - Fz k z) (M.T k) := (iBuz k hk).sub (iFz k)
    have a4 : IntegrableOn (fun z => Bee k z - (Bze k z - Le k z)) (M.T k) := (iBee k hk).sub a2
    obtain ⟨iR, eR⟩ := M.inOn_eq D (M.facts h hk)
    rw [eR, ← integral_sub (iLu k hk) iR,
      ← integral_sub (iBze k hk) (iLe k hk), ← integral_sub (iBuz k hk) (iFz k),
      ← integral_sub (iBee k hk) a2, ← integral_add a4 a3]
    refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
    obtain ⟨hSC, hT, -⟩ := M.mat_real (M.facts h hk).mat
    have y := work_symm hSC hT (S.str z) (D.epsR k z)
    have c1 : Bee k z = work (M.Ck k) (Z.str z) (S.ε k z) - work (M.Ck k) (D.epsR k z) (S.ε k z) :=
      by simp only [Bee]; rw [Z.ε_sub k z, work_sub_left]
    have c2 : work (M.Ck k) (D.epsR k z) (S.ε k z) =
        work (M.Ck k) (D.epsR k z) (S.str z) - work (M.Ck k) (D.epsR k z) (M.epsR k z) := by
      rw [S.ε_sub k z, work_sub_right]
    have c3 : Le k z = Lu k z -
        Mesh.loadR D k (fun a => Poly3.ev (M.u k a) z) (M.epsR k z) z := by
      simp only [Le, Lu, Mesh.loadR, S.ε_sub k z, e, mul_sub, Finset.sum_sub_distrib]
      ring
    have c4 : Mesh.loadR M k (fun a => Poly3.ev (D.u k a) z) (D.epsR k z) z = Fz k z := rfl
    change Lu k z - M.inR D k z = Bee k z - (Bze k z - Le k z) + (Buz k z - Fz k z)
    rw [Mesh.inR, c4, c1, c2, c3]
    simp only [Bze, Buz]
    linarith
  -- 5. Sum over the tetrahedra: the weak forms make everything but `Bee` vanish.
  have hsum : S.goal D - (M.goalEst D : ℝ) = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bee k z := by
    have hest : (M.goalEst D : ℝ) = (∑ k ∈ Finset.range M.n, (M.inOn D k : ℝ)) +
        D.forces (fun k a => Poly3.ev (M.u k a)) + M.forces (fun k a => Poly3.ev (zh k a)) := by
      rw [M.forces_poly (D := D) rfl rfl rfl rfl, M.forces_poly (D := M) rfl rfl rfl rfl,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Mesh.goalEst, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Mesh.goalTet]; push_cast; rfl
    have hDe : D.forces S.e = D.forces (fun _ => S.u) -
        D.forces (fun k a => Poly3.ev (M.u k a)) :=
      D.forces_sub (fun k hk a ha => S.cont k hk a ha)
        (fun k _ a _ => (Poly3.continuous_ev _).continuousOn)
    have p := Finset.sum_congr rfl fun k hk => per k (Finset.mem_range.1 hk)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib] at p
    have hg : S.goal D = (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Lu k z) +
      D.forces (fun _ => S.u) := rfl
    rw [hg, hest]
    linarith
  -- 6. Each `Bee` is at most a weighted mean of the two energy densities.
  set lam : ℝ := (tz : ℝ) / t
  have hl : 0 < lam := div_pos (by exact_mod_cast htz) (by exact_mod_cast ht)
  set eS : ℕ → P3 → ℝ := fun k z => work (M.Ck k) (S.ε k z) (S.ε k z)
  set eZ : ℕ → P3 → ℝ := fun k z => work (M.Ck k) (Z.ε k z) (Z.ε k z)
  have pw : ∀ k < M.n, ∀ z, |Bee k z| ≤ (lam * eS k z + eZ k z / lam) / 2 := by
    intro k hk z
    obtain ⟨hSC, hT, hS⟩ := M.mat_real (M.facts h hk).mat
    exact cross_le hSC hT hS hl (S.ε k z) (Z.ε k z)
  -- 7. The bound.
  have tu2 : S.energy ≤ (t : ℝ) ^ 2 := (S.energy_le h).trans (by exact_mod_cast bu)
  have tz2 : Z.energy ≤ (tz : ℝ) ^ 2 := (Z.energy_le hd).trans (by exact_mod_cast bz)
  have sS : S.energy = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, eS k z := rfl
  have sZ : Z.energy = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, eZ k z := rfl
  rw [hsum]
  have hb : |∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bee k z| ≤
      (lam * S.energy + Z.energy / lam) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [sS, sZ, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have iS : IntegrableOn (fun z => lam * eS k z) (M.T k) := (S.int_work hk).const_mul lam
    have iZ : IntegrableOn (fun z => eZ k z / lam) (M.T k) :=
      (Z.int_work (k := k) hk).div_const lam
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul, ← integral_div, ← integral_add iS iZ, ← integral_div]
    exact setIntegral_mono_on (iBee k hk).abs ((iS.add iZ).div_const 2) (M.T_meas k)
      fun z _ => pw k hk z
  refine hb.trans ?_
  have : (lam * S.energy + Z.energy / lam) / 2 ≤ (lam * (t : ℝ) ^ 2 + (tz : ℝ) ^ 2 / lam) / 2 := by
    gcongr
  refine this.trans (le_of_eq ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have htz' : (tz : ℝ) ≠ 0 := by exact_mod_cast htz.ne'
  simp only [lam]
  field_simp
  ring

end Sol

end ElasTet

end Englib
