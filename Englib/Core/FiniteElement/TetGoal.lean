/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetGoal.Defs
public import Englib.Core.FiniteElement.Tet

/-!
# A proved range for a quantity of interest on a mesh of tetrahedra

The energy bound (`HyperTet.Sol.energy_le`) is about the whole solid. Often one number matters
most: the average temperature of a small volume, or of the face a chip sits on, or an average heat
flow. Such a number is
`Q(u) = Σ ∫ (w₀ u + w · ∇u) + Σ (wₛ times the average of u on a face that is not fixed)`.

With the solution `z` of a second problem, the *dual* problem, whose load is `Q`, on the same mesh
and held at 0 on the fixed faces, the error of `Q` splits into a part that is computed exactly and a
part that is at most the product of the two energy errors. So `Q(u)` lies within `t · t_z` of a
fraction the checker computes (`goal_near`).

## Main definitions

* `HyperTet.Mesh.withDual`: the dual problem. `HyperTet.Mesh.goalEst`: the estimate.
* `HyperTet.Sol.goal`: the quantity of interest of the true solution.

## Main statements

* `HyperTet.Sol.goal_near`: **the quantity of interest is within `t · t_z` of the estimate**.

## Summary

- Contents: quantities of interest for finite elements on tetrahedra
- Results: **an average over a volume or over a surface of the true solution lies in a proved
  range**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

open DivTet PolyTet

namespace HyperTet

namespace Mesh

variable (M : Mesh)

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

/-- The integrand of `inOn`: the load of the dual problem on `u_h`, plus the load of the problem
on `z_h`, less `a ∇u_h · ∇z_h + c u_h z_h`. -/
noncomputable def inR (D : Mesh) (k : ℕ) (z : P3) : ℝ :=
  (Poly3.ev (D.f k) z * Poly3.ev (M.uh k) z +
      ∑ j, Poly3.ev (D.l k j) z * Poly3.ev (der j (M.uh k)) z) +
    (Poly3.ev (M.f k) z * Poly3.ev (D.uh k) z +
      ∑ j, Poly3.ev (M.l k j) z * Poly3.ev (der j (D.uh k)) z) -
    ((M.a k : ℝ) * ∑ j, Poly3.ev (der j (M.uh k)) z * Poly3.ev (der j (D.uh k)) z +
      (M.c k : ℝ) * (Poly3.ev (M.uh k) z * Poly3.ev (D.uh k) z))

lemma int_pp (k : ℕ) (p r : Poly) :
    IntegrableOn (fun z => Poly3.ev p z * Poly3.ev r z) (M.T k) :=
  M.int_cont ((Poly3.continuous_ev p).mul (Poly3.continuous_ev r)).continuousOn

lemma int_inR (D : Mesh) (k : ℕ) : IntegrableOn (M.inR D k) (M.T k) :=
  (((M.int_pp k _ _).add (M.int_sum fun _ => M.int_pp k _ _)).add
    ((M.int_pp k _ _).add (M.int_sum fun _ => M.int_pp k _ _))).sub
    (((M.int_sum fun _ => M.int_pp k _ _).const_mul _).add ((M.int_pp k _ _).const_mul _))

lemma dotOn_eq {k : ℕ} (hF : M.TetFacts k) (v w : Fin 3 → Poly) : (M.dotOn k v w : ℝ) =
    ∫ z in M.T k, ∑ j, Poly3.ev (v j) z * Poly3.ev (w j) z := by
  rw [integral_finsetSum _ fun j _ => M.int_pp k _ _, dotOn, Fin.sum_univ_three]
  push_cast
  simp only [M.mulOn_eq hF]

/-- `inOn` is the integral of `inR`. -/
lemma inOn_eq (D : Mesh) {k : ℕ} (hF : M.TetFacts k) :
    (M.inOn D k : ℝ) = ∫ z in M.T k, M.inR D k z := by
  have s := fun v w : Fin 3 → Poly => M.int_sum fun j => M.int_pp k (v j) (w j)
  have a1 := (M.int_pp k (D.f k) (M.uh k)).add (s (D.l k) fun j => der j (M.uh k))
  have a2 := (M.int_pp k (M.f k) (D.uh k)).add (s (M.l k) fun j => der j (D.uh k))
  simp only [Pi.add_def] at a1 a2
  have a3 := (s (fun j => der j (M.uh k)) fun j => der j (D.uh k)).const_mul (M.a k : ℝ)
  have a4 := (M.int_pp k (M.uh k) (D.uh k)).const_mul (M.c k : ℝ)
  have e : ∫ z in M.T k, M.inR D k z = _ :=
    integral_sub (a1.add a2) (a3.add a4)
  rw [e]
  rw [integral_add a1 a2, integral_add a3 a4,
    integral_add (M.int_pp k _ _) (s _ _), integral_add (M.int_pp k _ _) (s _ _),
    integral_const_mul, integral_const_mul]
  simp only [inOn, loadOn, formOn, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, M.dotOn_eq hF,
    M.mulOn_eq hF]

/-- `faceLoad` is one term of `inflowOf`, for a polynomial. -/
lemma faceLoad_eq (D : Mesh) (v : Poly) (k i : ℕ) : (M.faceLoad D v k i : ℝ) =
    if M.kind k i = 1 ∨ M.kind k i = 3 then
      ∫ t in DivTri.T0, 2 * (D.inflow k i : ℝ) * Poly3.ev v (M.on k i t) else 0 := by
  unfold faceLoad
  split_ifs
  · push_cast
    rw [← integral_ref, ← integral_const_mul]
    simp only [ev_onFace, on]
  · simp

/-- `faceForm` is one term of `exch`, for two polynomials. -/
lemma faceForm_eq (D : Mesh) (k i : ℕ) : (M.faceForm D k i : ℝ) = if M.kind k i = 3 then
    ∫ t in DivTri.T0, 2 * (M.h k i : ℝ) *
      (Poly3.ev (M.uh k) (M.on k i t) * Poly3.ev (D.uh k) (M.on k i t)) else 0 := by
  unfold faceForm
  split_ifs
  · push_cast
    rw [← integral_ref, ← integral_const_mul]
    simp only [Poly2.ev_mul, ev_onFace, on]
  · simp

/-- The sum of `faceForm` over the faces is `exch`. -/
lemma exch_poly (D : Mesh) :
    M.exch (fun k => Poly3.ev (M.uh k)) (fun k => Poly3.ev (D.uh k)) = ∑ k ∈ Finset.range M.n,
      ((M.faceForm D k 0 + M.faceForm D k 1 + M.faceForm D k 2 + M.faceForm D k 3 : ℚ) : ℝ) := by
  rw [exch, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  simp only [faceForm_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- `exch` of a difference on the left, for functions continuous on each tetrahedron. -/
lemma exch_sub_left {u v w : ℕ → P3 → ℝ} (hu : ∀ k < M.n, ContinuousOn (u k) (M.T k))
    (hv : ∀ k < M.n, ContinuousOn (v k) (M.T k)) (hw : ∀ k < M.n, ContinuousOn (w k) (M.T k)) :
    M.exch (fun k z => u k z - v k z) w = M.exch u w - M.exch v w := by
  rw [exch, exch, exch, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  split_ifs
  · have i : ∀ {u : ℕ → P3 → ℝ}, (∀ k < M.n, ContinuousOn (u k) (M.T k)) →
        IntegrableOn (fun t => 2 * (M.h x.1 x.2 : ℝ) *
          (u x.1 (M.on x.1 x.2 t) * w x.1 (M.on x.1 x.2 t))) DivTri.T0 :=
      fun hu => (M.int_on hi ((hu _ hk).mul (hw _ hk))).const_mul _
    rw [← integral_sub (i hu) (i hv)]
    refine setIntegral_congr_fun DivTri.T0_meas fun t _ => ?_
    ring
  · simp

/-- `exch` is symmetric. -/
lemma exch_comm (v w : ℕ → P3 → ℝ) : M.exch v w = M.exch w v := by
  simp only [exch, mul_comm]

/-- `exch` of two functions is at most a weighted mean of their own. -/
lemma exch_le (h : M.ok = true) {lam : ℝ} (hl : 0 < lam) {p q : ℕ → P3 → ℝ}
    (hp : ∀ k < M.n, ContinuousOn (p k) (M.T k)) (hq : ∀ k < M.n, ContinuousOn (q k) (M.T k)) :
    |M.exch q p| ≤ (lam * M.exch p p + M.exch q q / lam) / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [exch, exch, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  split_ifs with h3
  · have hh : (0 : ℝ) < M.h x.1 x.2 := ((M.facts h hk).face x.2 hi).h_pos h3
    have i : ∀ {u v : ℕ → P3 → ℝ}, (∀ k < M.n, ContinuousOn (u k) (M.T k)) →
        (∀ k < M.n, ContinuousOn (v k) (M.T k)) →
        IntegrableOn (fun t => 2 * (M.h x.1 x.2 : ℝ) *
          (u x.1 (M.on x.1 x.2 t) * v x.1 (M.on x.1 x.2 t))) DivTri.T0 :=
      fun hu hv => (M.int_on hi ((hu _ hk).mul (hv _ hk))).const_mul _
    have i1 := (i hp hp).const_mul lam
    have i2 := (i hq hq).div_const lam
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul, ← integral_div, ← integral_add i1 i2, ← integral_div]
    refine setIntegral_mono (i hq hp).abs ((i1.add i2).div_const 2) fun t => ?_
    set a := p x.1 (M.on x.1 x.2 t)
    set b := q x.1 (M.on x.1 x.2 t)
    set H : ℝ := (M.h x.1 x.2 : ℝ)
    have hl0 : lam ≠ 0 := hl.ne'
    have e1 : (lam * (2 * H * (a * a)) + 2 * H * (b * b) / lam) / 2 - 2 * H * (b * a) =
        H * (lam * a - b) ^ 2 / lam := by field_simp; ring
    have e2 : (lam * (2 * H * (a * a)) + 2 * H * (b * b) / lam) / 2 + 2 * H * (b * a) =
        H * (lam * a + b) ^ 2 / lam := by field_simp; ring
    have f1 : 0 ≤ H * (lam * a - b) ^ 2 / lam := by positivity
    have f2 : 0 ≤ H * (lam * a + b) ^ 2 / lam := by positivity
    rw [abs_le]; constructor <;> linarith
  · simp

/-- The sum of `faceLoad` over the faces is `inflowOf`, for a mesh `D` with the same shape. -/
lemma inflowOf_poly {D : Mesh} (hn : D.n = M.n) (hk : D.kind = M.kind) (hp : D.p = M.p)
    (v : ℕ → Poly) :
    D.inflowOf (fun k => Poly3.ev (v k)) = ∑ k ∈ Finset.range M.n,
      ((M.faceLoad D (v k) k 0 + M.faceLoad D (v k) k 1 + M.faceLoad D (v k) k 2 +
        M.faceLoad D (v k) k 3 : ℚ) : ℝ) := by
  have ho : D.on = M.on := by funext k i t; simp only [on, fP, fQ, fR, hp]
  rw [inflowOf, Finset.sum_product, hn]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  simp only [faceLoad_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hk, ho]

/-- `inflowOf` of a difference, for functions continuous on each tetrahedron. -/
lemma inflowOf_sub {v w : ℕ → P3 → ℝ} (hv : ∀ k < M.n, ContinuousOn (v k) (M.T k))
    (hw : ∀ k < M.n, ContinuousOn (w k) (M.T k)) :
    M.inflowOf (fun k z => v k z - w k z) = M.inflowOf v - M.inflowOf w := by
  rw [inflowOf, inflowOf, inflowOf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  split_ifs
  · have i : ∀ {u : ℕ → P3 → ℝ}, (∀ k < M.n, ContinuousOn (u k) (M.T k)) →
        IntegrableOn (fun t => 2 * (M.inflow x.1 x.2 : ℝ) * u x.1 (M.on x.1 x.2 t)) DivTri.T0 :=
      fun hu => (fi_int (hu _ hk) fun t ht => M.on_mem hi ht).const_mul _
    rw [← integral_sub (i hv) (i hw)]
    refine setIntegral_congr_fun DivTri.T0_meas fun t _ => ?_
    ring
  · simp

end Mesh

namespace Sol

variable {M : Mesh}

/-- The quantity of interest for the true solution:
`Σ ∫ (w₀ u + w · ∇u) + Σ (wₛ times the average of u on a face that is not fixed)`, with the
weights of the dual problem `D`. -/
noncomputable def goal (S : Sol M) (D : Mesh) : ℝ :=
  (∑ k ∈ Finset.range M.n, ∫ z in M.T k,
    (Poly3.ev (D.f k) z * S.u z + ∑ j, Poly3.ev (D.l k j) z * S.u' z (E j))) +
      D.inflowOf fun _ => S.u

lemma int_prod {k : ℕ} {f g : P3 → ℝ} (hf : IntegrableOn f (M.T k))
    (hf2 : IntegrableOn (fun z => f z ^ 2) (M.T k)) (hg : IntegrableOn g (M.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) :
    IntegrableOn (fun z => f z * g z) (M.T k) := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall
      fun z => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]

/-- The energy density of the error. -/
noncomputable def en (S : Sol M) (k : ℕ) (z : P3) : ℝ :=
  (M.a k : ℝ) * ∑ j, S.ed k j z ^ 2 + (M.c k : ℝ) * S.e k z ^ 2

lemma int_en (S : Sol M) {k : ℕ} (hk : k < M.n) : IntegrableOn (S.en k) (M.T k) :=
  ((M.int_sum fun j => S.int_ed2 hk j).const_mul _).add
    ((M.int_cont ((S.e_cont hk).pow 2)).const_mul _)

/-- The cross term of two errors is at most a weighted mean of their energies. -/
lemma cross_le {lam A C : ℝ} (hl : 0 < lam) (hA : 0 ≤ A) (hC : 0 ≤ C) (p q : Fin 3 → ℝ)
    (p4 q4 : ℝ) : |A * ∑ j, q j * p j + C * q4 * p4| ≤ (lam * (A * ∑ j, p j ^ 2 + C * p4 ^ 2) +
      (A * ∑ j, q j ^ 2 + C * q4 ^ 2) / lam) / 2 := by
  have hl0 : lam ≠ 0 := hl.ne'
  have e1 : (lam * (A * ∑ j, p j ^ 2 + C * p4 ^ 2) + (A * ∑ j, q j ^ 2 + C * q4 ^ 2) / lam) / 2 -
      (A * ∑ j, q j * p j + C * q4 * p4) =
      (A * ∑ j, (lam * p j - q j) ^ 2 + C * (lam * p4 - q4) ^ 2) / (2 * lam) := by
    simp only [Fin.sum_univ_three]; field_simp; ring
  have e2 : (lam * (A * ∑ j, p j ^ 2 + C * p4 ^ 2) + (A * ∑ j, q j ^ 2 + C * q4 ^ 2) / lam) / 2 +
      (A * ∑ j, q j * p j + C * q4 * p4) =
      (A * ∑ j, (lam * p j + q j) ^ 2 + C * (lam * p4 + q4) ^ 2) / (2 * lam) := by
    simp only [Fin.sum_univ_three]; field_simp; ring
  have f1 : 0 ≤ (A * ∑ j, (lam * p j - q j) ^ 2 + C * (lam * p4 - q4) ^ 2) / (2 * lam) := by
    positivity
  have f2 : 0 ≤ (A * ∑ j, (lam * p j + q j) ^ 2 + C * (lam * p4 + q4) ^ 2) / (2 * lam) := by
    positivity
  rw [abs_le]; constructor <;> linarith

variable (S : Sol M) {w0 zh : ℕ → Poly} {w ds : ℕ → Fin 3 → Poly} {ws : ℕ → ℕ → ℚ}

/-- **The quantity of interest is within `t · t_z` of `goalEst`**: if the problem and its dual
pass the checks, with `η² ≤ t²` and `η_z² ≤ t_z²`, then for the true solutions `u` and `z`,
whatever they are, `|Q(u) − goalEst| ≤ t · t_z`. -/
theorem goal_near (h : M.ok = true) (hd : (M.withDual w0 w ws zh ds).ok = true)
    (Z : Sol (M.withDual w0 w ws zh ds)) {t tz : ℚ} (ht : 0 < t) (htz : 0 < tz)
    (bu : M.eta2 ≤ t ^ 2) (bz : (M.withDual w0 w ws zh ds).eta2 ≤ tz ^ 2) :
    |S.goal (M.withDual w0 w ws zh ds) - (M.goalEst (M.withDual w0 w ws zh ds) : ℝ)| ≤
      (t : ℝ) * tz := by
  set D := M.withDual w0 w ws zh ds with hD
  -- Names for the pieces, per tetrahedron.
  set Lu : ℕ → P3 → ℝ := fun k z =>
    Poly3.ev (D.f k) z * S.u z + ∑ j, Poly3.ev (D.l k j) z * S.u' z (E j)
  set Le : ℕ → P3 → ℝ := fun k z =>
    Poly3.ev (D.f k) z * S.e k z + ∑ j, Poly3.ev (D.l k j) z * S.ed k j z
  set Bze : ℕ → P3 → ℝ := fun k z =>
    (M.a k : ℝ) * ∑ j, Z.u' z (E j) * S.ed k j z + (M.c k : ℝ) * Z.u z * S.e k z
  set Buz : ℕ → P3 → ℝ := fun k z =>
    (M.a k : ℝ) * ∑ j, S.u' z (E j) * Poly3.ev (der j (zh k)) z +
      (M.c k : ℝ) * S.u z * Poly3.ev (zh k) z
  set Fz : ℕ → P3 → ℝ := fun k z => Poly3.ev (M.f k) z * Poly3.ev (zh k) z +
    ∑ j, Poly3.ev (M.l k j) z * Poly3.ev (der j (zh k)) z
  set Bee : ℕ → P3 → ℝ := fun k z =>
    (M.a k : ℝ) * ∑ j, Z.ed k j z * S.ed k j z + (M.c k : ℝ) * Z.e k z * S.e k z
  -- 1. The dual weak form, tested with `e = u − u_h`.
  have w1 : ∀ k z j, (S.u' z - dP (M.uh k) z) (E j) = S.ed k j z := by
    intro k z j; simp only [sub_apply, Mesh.dP_der, ed]
  have admD : Adm D (fun k => S.e k) (fun k z => S.u' z - dP (M.uh k) z) := by
    refine ⟨fun k hk => S.e_cont hk,
      fun k hk z hz => (S.diff k hk z hz).sub (Poly3.hasFDerivAt_ev (M.uh k) z), ?_, ?_, ?_, ?_⟩
    · intro k hk j; simp only [w1]; exact S.int_ed hk j
    · intro k hk j; simp only [w1]; exact S.int_ed2 hk j
    · intro k hk i hi h0 t _
      have := ((M.facts h hk).face i hi).nbr_uh h0 t
      change S.e k (M.on k i t) = S.e (M.nbr k i).1 (M.on k i t)
      simp only [e, this]
    · intro k hk i hi h2 t ht
      change S.e k (M.on k i t) = 0
      simp only [e, S.fixed k hk i hi h2 t ht, ((M.facts h hk).face i hi).fix h2 t, sub_self]
  have wD := Z.weak _ _ admD
  simp only [w1] at wD
  -- 2. The weak form of the problem, tested with `z_h`.
  have admP : Adm M (fun k => Poly3.ev (zh k)) (fun k z => dP (zh k) z) := by
    refine ⟨fun k _ => (Poly3.continuous_ev _).continuousOn,
      fun k _ z _ => Poly3.hasFDerivAt_ev _ z, ?_, ?_, ?_, ?_⟩
    · intro k _ j; exact M.int_cont (dP_cont _ j).continuousOn
    · intro k _ j; exact M.int_cont ((dP_cont _ j).pow 2).continuousOn
    · intro k hk i hi h0 t _
      exact ((D.facts hd hk).face i hi).nbr_uh h0 t
    · intro k hk i hi h2 t _
      exact (((D.facts hd hk).face i hi).fix h2 t).trans
        (show Poly3.ev ([] : Poly) (M.on k i t) = 0 by simp [Poly3.ev])
  have wP := S.weak _ _ admP
  simp only [Mesh.dP_der] at wP
  -- 3. Integrability of the pieces.
  have cP : ∀ (p : Poly) (k : ℕ), ContinuousOn (Poly3.ev p) (M.T k) :=
    fun p _ => (Poly3.continuous_ev p).continuousOn
  have iBee : ∀ k < M.n, IntegrableOn (Bee k) (M.T k) := fun k hk => by
    have h1 := M.int_sum fun j =>
      int_prod (Z.int_ed hk j) (Z.int_ed2 hk j) (S.int_ed hk j) (S.int_ed2 hk j)
    have h2 := M.int_cont ((Z.e_cont hk).mul (S.e_cont hk))
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Bee]; ring
  have iBze : ∀ k < M.n, IntegrableOn (Bze k) (M.T k) := fun k hk => by
    have h1 := M.int_sum fun j =>
      int_prod (Z.int k hk j) (Z.sq k hk j) (S.int_ed hk j) (S.int_ed2 hk j)
    have h2 := M.int_cont ((Z.cont k hk).mul (S.e_cont hk))
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Bze]; ring
  have iLe : ∀ k < M.n, IntegrableOn (Le k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((cP (D.f k) k).mul (S.e_cont hk))
    have h2 := M.int_sum fun j => M.int_mul (S.int_ed hk j) (D.l k j)
    refine IntegrableOn.congr_fun (h1.add h2) (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Le, Fin.sum_univ_three]; ring
  have iBuz : ∀ k < M.n, IntegrableOn (Buz k) (M.T k) := fun k hk => by
    have h1 := M.int_sum fun j => M.int_mul (S.int k hk j) (der j (zh k))
    have h2 := M.int_cont ((S.cont k hk).mul (cP (zh k) k))
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Buz]; ring
  have iFz : ∀ k, IntegrableOn (Fz k) (M.T k) := fun k =>
    M.int_cont (((cP _ k).mul (cP _ k)).add
      (continuousOn_finsetSum _ fun j _ => (cP _ k).mul (cP _ k)))
  have iLu : ∀ k < M.n, IntegrableOn (Lu k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((cP (D.f k) k).mul (S.cont k hk))
    have h2 := M.int_sum fun j => M.int_mul (S.int k hk j) (D.l k j)
    refine IntegrableOn.congr_fun (h1.add h2) (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Lu, Fin.sum_univ_three]; ring
  -- 4. Per tetrahedron: `∫ Lu − inOn = ∫ Bee − (∫ Bze − ∫ Le) + (∫ Buz − ∫ Fz)`.
  have per : ∀ k < M.n, (∫ z in M.T k, Lu k z) - (M.inOn D k : ℝ) =
      (∫ z in M.T k, Bee k z) - ((∫ z in M.T k, Bze k z) - ∫ z in M.T k, Le k z) +
        ((∫ z in M.T k, Buz k z) - ∫ z in M.T k, Fz k z) := by
    intro k hk
    have a2 : IntegrableOn (fun z => Bze k z - Le k z) (M.T k) := (iBze k hk).sub (iLe k hk)
    have a3 : IntegrableOn (fun z => Buz k z - Fz k z) (M.T k) := (iBuz k hk).sub (iFz k)
    have a4 : IntegrableOn (fun z => Bee k z - (Bze k z - Le k z)) (M.T k) := (iBee k hk).sub a2
    rw [M.inOn_eq D (M.facts h hk), ← integral_sub (iLu k hk) (M.int_inR D k),
      ← integral_sub (iBze k hk) (iLe k hk), ← integral_sub (iBuz k hk) (iFz k),
      ← integral_sub (iBee k hk) a2, ← integral_add a4 a3]
    refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
    simp only [Mesh.inR, Lu, Bee, Bze, Le, Buz, Fz, e, ed, D, Mesh.withDual,
      Fin.sum_univ_three]
    ring
  -- 5. Sum over the tetrahedra: by the weak forms, only the product of the errors is left.
  have hsum : S.goal D - (M.goalEst D : ℝ) =
      (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bee k z) + M.exch Z.e S.e := by
    have hest : (M.goalEst D : ℝ) = (∑ k ∈ Finset.range M.n, (M.inOn D k : ℝ)) +
        D.inflowOf (fun k => Poly3.ev (M.uh k)) + M.inflowOf (fun k => Poly3.ev (zh k)) -
          M.exch (fun k => Poly3.ev (M.uh k)) (fun k => Poly3.ev (zh k)) := by
      have hx := M.exch_poly D
      change M.exch _ (fun k => Poly3.ev (zh k)) = _ at hx
      rw [M.inflowOf_poly (D := D) rfl rfl rfl, M.inflowOf_poly (D := M) rfl rfl rfl, hx,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Mesh.goalEst, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Mesh.goalTet]; push_cast; rfl
    have hDe : D.inflowOf S.e = D.inflowOf (fun _ => S.u) -
        D.inflowOf (fun k => Poly3.ev (M.uh k)) :=
      D.inflowOf_sub (fun k hk => S.cont k hk) (fun k _ => (Poly3.continuous_ev _).continuousOn)
    have cS : ∀ k < M.n, ContinuousOn S.u (M.T k) := S.cont
    have cZ : ∀ k < M.n, ContinuousOn Z.u (M.T k) := Z.cont
    have cp : ∀ (p : ℕ → Poly) (k : ℕ), k < M.n → ContinuousOn (Poly3.ev (p k)) (M.T k) :=
      fun p k _ => (Poly3.continuous_ev _).continuousOn
    -- `exch (Z − z_h) (S − u_h)`, multiplied out.
    have x1 : M.exch Z.e S.e = M.exch (fun _ => Z.u) S.e - M.exch (fun k => Poly3.ev (zh k)) S.e :=
      M.exch_sub_left cZ (cp zh) fun k hk => S.e_cont hk
    have x2 : M.exch S.e (fun k => Poly3.ev (zh k)) = M.exch (fun _ => S.u)
        (fun k => Poly3.ev (zh k)) - M.exch (fun k => Poly3.ev (M.uh k)) fun k => Poly3.ev (zh k) :=
      M.exch_sub_left cS (cp M.uh) (cp zh)
    have x3 := M.exch_comm (fun k => Poly3.ev (zh k)) S.e
    have z1 : (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bze k z) + M.exch (fun _ => Z.u) S.e =
        (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Le k z) + D.inflowOf S.e := wD
    have z2 : (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Buz k z) +
        M.exch (fun _ => S.u) (fun k => Poly3.ev (zh k)) =
          (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Fz k z) +
          M.inflowOf (fun k => Poly3.ev (zh k)) := wP
    have p := Finset.sum_congr rfl fun k hk => per k (Finset.mem_range.1 hk)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib] at p
    have hg : S.goal D = (∑ k ∈ Finset.range M.n, ∫ z in M.T k, Lu k z) +
      D.inflowOf (fun _ => S.u) := rfl
    rw [hg, hest]
    linarith
  -- 6. Each `Bee` is at most a weighted mean of the two energy densities.
  set lam : ℝ := (tz : ℝ) / t
  have hl : 0 < lam := div_pos (by exact_mod_cast htz) (by exact_mod_cast ht)
  have pw : ∀ k < M.n, ∀ z, |Bee k z| ≤ (lam * S.en k z + Z.en k z / lam) / 2 := by
    intro k hk z
    have ha : (0 : ℝ) < (M.a k : ℝ) := (M.facts h hk).a_pos
    have hc : (0 : ℝ) ≤ (M.c k : ℝ) := (M.facts h hk).c_nonneg
    exact cross_le hl ha.le hc (fun j => S.ed k j z) (fun j => Z.ed k j z) (S.e k z) (Z.e k z)
  -- 7. The bound.
  have tu2 : S.energy ≤ (t : ℝ) ^ 2 := (S.energy_le h).trans (by exact_mod_cast bu)
  have tz2 : Z.energy ≤ (tz : ℝ) ^ 2 := (Z.energy_le hd).trans (by exact_mod_cast bz)
  set vS : ℝ := ∑ k ∈ Finset.range M.n, ∫ z in M.T k, S.en k z with hvS
  set vZ : ℝ := ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Z.en k z with hvZ
  have sS : S.energy = vS + M.exch S.e S.e := rfl
  have sZ : Z.energy = vZ + M.exch Z.e Z.e := rfl
  rw [hsum]
  have hv : |∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bee k z| ≤ (lam * vS + vZ / lam) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hvS, hvZ, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have iS : IntegrableOn (fun z => lam * S.en k z) (M.T k) := (S.int_en hk).const_mul lam
    have iZ : IntegrableOn (fun z => Z.en k z / lam) (M.T k) := (Z.int_en hk).div_const lam
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul, ← integral_div, ← integral_add iS iZ, ← integral_div]
    exact setIntegral_mono_on (iBee k hk).abs ((iS.add iZ).div_const 2) (M.T_meas k)
      fun z _ => pw k hk z
  have hx := M.exch_le h hl (p := S.e) (q := Z.e) (fun k hk => S.e_cont hk)
    fun k hk => Z.e_cont (k := k) hk
  have hb : |(∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bee k z) + M.exch Z.e S.e| ≤
      (lam * S.energy + Z.energy / lam) / 2 := by
    refine (abs_add_le _ _).trans ((add_le_add hv hx).trans (le_of_eq ?_))
    rw [sS, sZ]; ring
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

end HyperTet

end Englib
