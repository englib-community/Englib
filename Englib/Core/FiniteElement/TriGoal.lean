/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.Tri

/-!
# Proved ranges for a quantity of interest on a triangle mesh

The bound of `Englib.Core.FiniteElement.Tri` is on the error over the whole region. Engineers often
need one number instead: a torsion constant, an average temperature, the average stress over a
small area. This module bounds such a number from both sides.

The quantity is `Q(u) = Σ ∫ (w₀ u + wₓ ∂u/∂x + w_y ∂u/∂y)` over the triangles, with weights `w₀`,
`wₓ`, `w_y` (polynomials, per triangle). Examples: `w₀ = 2` gives the torsion constant of a bar
from Prandtl's stress function; `w_y = 1 / area` on a few triangles near a corner, 0 elsewhere,
gives the average shear stress there. That average is finite even where the stress at a point
has no upper limit (a sharp inner corner).

The method (the dual problem): a second finite element result `z_h`, with its own balanced flux,
for the same model with the load `Q` (`f = w₀`, a load on the slope `(wₓ, w_y)`, and `0` on the
fixed sides). If both results pass the checks of `HypercircleTri`, with bounds `t` and `t_z`, then

`|Q(u) − (Q(u_h) + R)| ≤ t · t_z`,

where `R = Σ ∫ (f z_h + F · ∇z_h − a ∇u_h · ∇z_h − c u_h z_h)` is computed exactly
(`goal_near`). Both `Q(u_h)` and `R` are integrals of polynomials over triangles, computed with
fractions.

## Main definitions

* `HyperTri.Mesh.withDual`: the dual problem on the same mesh.
* `HyperTri.Mesh.goalEst`: `Q(u_h) + R`, computed with fractions.
* `HyperTri.Sol.goal`: the quantity `Q` for the true solution.

## Main statements

* `HyperTri.Sol.goal_near`: **the quantity is within `t · t_z` of `goalEst`**.

## Summary

- Contents: a range for one number on triangle meshes
- Results: **a quantity such as a torsion constant or an average stress lies in a range computed
  exactly**, whatever the true solution
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace HyperTri

open Poly2 DivTri PolyTri

namespace Mesh

variable (M : Mesh)

/-- The dual problem on the same mesh: the load is the quantity of interest (`w0`, and the load
on the slope `wx`, `wy`), the fixed sides are held at 0, `zh` is its finite element solution and
`dsx`, `dsy` its balanced flux. -/
def withDual (w0 wx wy zh dsx dsy : ℕ → List (List ℚ)) : Mesh :=
  { M with f := w0, fx := wx, fy := wy, uh := zh, sx := dsx, sy := dsy, g := [] }

/-- `Q(u_h)` on triangle `k`, as a polynomial: `w₀ u_h + wₓ ∂u_h/∂x + w_y ∂u_h/∂y`. -/
def goalPoly (D : Mesh) (k : ℕ) : List (List ℚ) :=
  add (mul (D.f k) (M.uh k)) (add (mul (D.fx k) (dx (M.uh k))) (mul (D.fy k) (dy (M.uh k))))

/-- The rest `R` on triangle `k`, as a polynomial:
`f z_h + F · ∇z_h − a ∇u_h · ∇z_h − c u_h z_h`. -/
def restPoly (D : Mesh) (k : ℕ) : List (List ℚ) :=
  sub2 (add (mul (M.f k) (D.uh k)) (add (mul (M.fx k) (dx (D.uh k))) (mul (M.fy k) (dy (D.uh k)))))
    (add (smul (M.a k) (add (mul (dx (M.uh k)) (dx (D.uh k))) (mul (dy (M.uh k)) (dy (D.uh k)))))
      (smul (M.c k) (mul (M.uh k) (D.uh k))))

/-- **The estimate** `Q(u_h) + R`, computed with fractions. -/
def goalEst (D : Mesh) : ℚ :=
  ∑ k ∈ Finset.range M.n, (intTri (M.goalPoly D k) (M.p k 0) (M.p k 1) (M.p k 2) +
    intTri (M.restPoly D k) (M.p k 0) (M.p k 1) (M.p k 2))

end Mesh

namespace Sol

variable {M : Mesh}

/-- The quantity of interest for the true solution: `Σ ∫ (w₀ u + wₓ ∂u/∂x + w_y ∂u/∂y)`, with
the weights of the dual problem `D`. -/
noncomputable def goal (S : Sol M) (D : Mesh) : ℝ :=
  ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
    (Poly2.ev (D.f k) z * S.u z + (Poly2.ev (D.fx k) z * S.u' z (1, 0) +
      Poly2.ev (D.fy k) z * S.u' z (0, 1)))

lemma int_prod {k : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IntegrableOn f (M.T k))
    (hf2 : IntegrableOn (fun z => f z ^ 2) (M.T k)) (hg : IntegrableOn g (M.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (M.T k)) :
    IntegrableOn (fun z => f z * g z) (M.T k) := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall
      fun z => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]

lemma int_En (S : Sol M) {k : ℕ} (hk : k < M.n) :
    IntegrableOn (fun z => (M.a k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) + (M.c k : ℝ) * S.e k z ^ 2)
      (M.T k) :=
  (((S.int_ex2 hk).add (S.int_ey2 hk)).const_mul _).add
    ((M.int_cont ((S.e_cont hk).pow 2)).const_mul _)

lemma ev_intTri {k : ℕ} (hk : k < M.n) (h : M.ok = true) (p : List (List ℚ)) :
    ∫ z in M.T k, Poly2.ev p z = (intTri p (M.p k 0) (M.p k 1) (M.p k 2) : ℝ) :=
  integral_tri p (M.facts h hk).J_pos

/-- The cross term of two errors is at most a weighted mean of their energies:
`|a (q·p) + c q₃ p₃| ≤ (λ (a |p|² + c p₃²) + (a |q|² + c q₃²) / λ) / 2` for `λ > 0`. -/
lemma cross_le {lam A C : ℝ} (hl : 0 < lam) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (p1 p2 p3 q1 q2 q3 : ℝ) :
    |A * (q1 * p1 + q2 * p2) + C * q3 * p3| ≤ (lam * (A * (p1 ^ 2 + p2 ^ 2) + C * p3 ^ 2) +
      (A * (q1 ^ 2 + q2 ^ 2) + C * q3 ^ 2) / lam) / 2 := by
  have hl0 : lam ≠ 0 := hl.ne'
  have e1 : (lam * (A * (p1 ^ 2 + p2 ^ 2) + C * p3 ^ 2) + (A * (q1 ^ 2 + q2 ^ 2) + C * q3 ^ 2)
      / lam) / 2 - (A * (q1 * p1 + q2 * p2) + C * q3 * p3) =
      (A * ((lam * p1 - q1) ^ 2 + (lam * p2 - q2) ^ 2) + C * (lam * p3 - q3) ^ 2) / (2 * lam) := by
    field_simp; ring
  have e2 : (lam * (A * (p1 ^ 2 + p2 ^ 2) + C * p3 ^ 2) + (A * (q1 ^ 2 + q2 ^ 2) + C * q3 ^ 2)
      / lam) / 2 + (A * (q1 * p1 + q2 * p2) + C * q3 * p3) =
      (A * ((lam * p1 + q1) ^ 2 + (lam * p2 + q2) ^ 2) + C * (lam * p3 + q3) ^ 2) / (2 * lam) := by
    field_simp; ring
  have f1 : 0 ≤ (A * ((lam * p1 - q1) ^ 2 + (lam * p2 - q2) ^ 2) + C * (lam * p3 - q3) ^ 2) /
    (2 * lam) := by positivity
  have f2 : 0 ≤ (A * ((lam * p1 + q1) ^ 2 + (lam * p2 + q2) ^ 2) + C * (lam * p3 + q3) ^ 2) /
    (2 * lam) := by positivity
  rw [abs_le]; constructor <;> linarith

variable (S : Sol M) {w0 wx wy zh dsx dsy : ℕ → List (List ℚ)}

/-- **The quantity of interest is within `t · t_z` of `goalEst`**: if the problem and its dual
pass the checks, with `η² ≤ t²` and `η_z² ≤ t_z²`, then for the true solutions `u` and `z`,
whatever they are, `|Q(u) − goalEst| ≤ t · t_z`. -/
theorem goal_near (h : M.ok = true)
    (hd : (M.withDual w0 wx wy zh dsx dsy).ok = true)
    (Z : Sol (M.withDual w0 wx wy zh dsx dsy)) {t tz : ℚ} (ht : 0 < t) (htz : 0 < tz)
    (bu : M.eta2 ≤ t ^ 2) (bz : (M.withDual w0 wx wy zh dsx dsy).eta2 ≤ tz ^ 2) :
    |S.goal (M.withDual w0 wx wy zh dsx dsy) -
        (M.goalEst (M.withDual w0 wx wy zh dsx dsy) : ℝ)| ≤ (t : ℝ) * tz := by
  set D := M.withDual w0 wx wy zh dsx dsy with hD
  have hseg : D.seg = M.seg := rfl
  have hnbr : D.nbr = M.nbr := rfl
  -- Names for the pieces, per triangle.
  set U := M.uh
  set Lu : ℕ → ℝ × ℝ → ℝ := fun k z => Poly2.ev (D.f k) z * S.u z +
    (Poly2.ev (D.fx k) z * S.u' z (1, 0) + Poly2.ev (D.fy k) z * S.u' z (0, 1))
  set Le : ℕ → ℝ × ℝ → ℝ := fun k z => Poly2.ev (D.f k) z * S.e k z +
    (Poly2.ev (D.fx k) z * S.ex k z + Poly2.ev (D.fy k) z * S.ey k z)
  set Bze : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (M.a k : ℝ) * (Z.u' z (1, 0) * S.ex k z + Z.u' z (0, 1) * S.ey k z) +
      (M.c k : ℝ) * Z.u z * S.e k z
  set Buz : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (M.a k : ℝ) * (S.u' z (1, 0) * Poly2.ev (dx (zh k)) z +
      S.u' z (0, 1) * Poly2.ev (dy (zh k)) z) +
      (M.c k : ℝ) * S.u z * Poly2.ev (zh k) z
  set Fz : ℕ → ℝ × ℝ → ℝ := fun k z => Poly2.ev (M.f k) z * Poly2.ev (zh k) z +
    (Poly2.ev (M.fx k) z * Poly2.ev (dx (zh k)) z + Poly2.ev (M.fy k) z * Poly2.ev (dy (zh k)) z)
  set Bee : ℕ → ℝ × ℝ → ℝ := fun k z =>
    (M.a k : ℝ) * (Z.ex k z * S.ex k z + Z.ey k z * S.ey k z) + (M.c k : ℝ) * Z.e k z * S.e k z
  -- Values of the two exact polynomials.
  have gP : ∀ k z, Poly2.ev (M.goalPoly D k) z = Poly2.ev (D.f k) z * Poly2.ev (U k) z +
      (Poly2.ev (D.fx k) z * Poly2.ev (dx (U k)) z +
        Poly2.ev (D.fy k) z * Poly2.ev (dy (U k)) z) := by
    intro k z; simp [Mesh.goalPoly, ev_add, ev_mul, U]
  have rP : ∀ k z, Poly2.ev (M.restPoly D k) z = Fz k z -
      ((M.a k : ℝ) * (Poly2.ev (dx (U k)) z * Poly2.ev (dx (zh k)) z +
        Poly2.ev (dy (U k)) z * Poly2.ev (dy (zh k)) z) +
        (M.c k : ℝ) * (Poly2.ev (U k) z * Poly2.ev (zh k) z)) := by
    intro k z; simp [Mesh.restPoly, Mesh.ev_sub2, ev_add, ev_mul, ev_smul, Fz, D, Mesh.withDual, U]
  -- 1. The dual weak form, tested with `e = u − u_h`.
  have w1 : ∀ k z, (S.u' z - Mesh.dP (M.uh k) z) (1, 0) = S.ex k z := by
    intro k z; simp only [sub_apply, Mesh.dP_10, ex]
  have w2 : ∀ k z, (S.u' z - Mesh.dP (M.uh k) z) (0, 1) = S.ey k z := by
    intro k z; simp only [sub_apply, Mesh.dP_01, ey]
  have admD : Adm D (fun k => S.e k) (fun k z => S.u' z - Mesh.dP (M.uh k) z) := by
    refine ⟨fun k hk => S.e_cont hk,
      fun k hk z hz => (S.diff k hk z hz).sub (hasFDerivAt_ev (M.uh k) z), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp only [w1]; exact S.int_ex hk
    · intro k hk; simp only [w2]; exact S.int_ey hk
    · intro k hk; simp only [w1]; exact S.int_ex2 hk
    · intro k hk; simp only [w2]; exact S.int_ey2 hk
    · intro k hk i hi h0 t _
      rw [hseg, hnbr]
      simp only [e, ((M.facts h hk).side i hi).nbr_uh h0 t]
    · intro k hk i hi h2 t ht
      rw [hseg]
      simp only [e, S.fixed k hk i hi h2 t ht, ((M.facts h hk).side i hi).fix h2 t, sub_self]
  have wD := Z.weak _ _ admD
  simp only [w1, w2] at wD
  -- 2. The weak form of the problem, tested with `z_h`.
  have admP : Adm M (fun k => Poly2.ev (zh k)) (fun k z => Mesh.dP (zh k) z) := by
    refine ⟨fun k _ => (Poly2.continuous_ev _).continuousOn, fun k _ z _ => hasFDerivAt_ev _ z,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; simp only [Mesh.dP_10]; exact M.int_cont (Poly2.continuous_ev _).continuousOn
    · intro k _; simp only [Mesh.dP_01]; exact M.int_cont (Poly2.continuous_ev _).continuousOn
    · intro k _; simp only [Mesh.dP_10]
      exact M.int_cont ((Poly2.continuous_ev _).pow 2).continuousOn
    · intro k _; simp only [Mesh.dP_01]
      exact M.int_cont ((Poly2.continuous_ev _).pow 2).continuousOn
    · intro k hk i hi h0 t _
      exact ((D.facts hd hk).side i hi).nbr_uh h0 t
    · intro k hk i hi h2 t _
      exact (((D.facts hd hk).side i hi).fix h2 t).trans
        (show Poly2.ev ([] : List (List ℚ)) (M.seg k i t) = 0 by simp [Poly2.ev])
  have wP := S.weak _ _ admP
  simp only [Mesh.dP_10, Mesh.dP_01] at wP
  -- 3. Integrability of the pieces.
  have cZh : ∀ k, ContinuousOn (fun z => Poly2.ev (zh k) z) (M.T k) :=
    fun k => (Poly2.continuous_ev _).continuousOn
  have iBee : ∀ k < M.n, IntegrableOn (Bee k) (M.T k) := fun k hk => by
    have h1 := (int_prod (Z.int_ex hk) (Z.int_ex2 hk) (S.int_ex hk) (S.int_ex2 hk)).add
      (int_prod (Z.int_ey hk) (Z.int_ey2 hk) (S.int_ey hk) (S.int_ey2 hk))
    have h2 := M.int_cont ((Z.e_cont hk).mul (S.e_cont hk))
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Bee]; ring
  have iBze : ∀ k < M.n, IntegrableOn (Bze k) (M.T k) := fun k hk => by
    have h1 := (int_prod (Z.intx k hk) (Z.sqx k hk) (S.int_ex hk) (S.int_ex2 hk)).add
      (int_prod (Z.inty k hk) (Z.sqy k hk) (S.int_ey hk) (S.int_ey2 hk))
    have h2 := M.int_cont ((Z.cont k hk).mul (S.e_cont hk))
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Bze]; ring
  have iLe : ∀ k < M.n, IntegrableOn (Le k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((Poly2.continuous_ev (D.f k)).continuousOn.mul (S.e_cont hk))
    have h2 := (M.int_mul (S.int_ex hk) (D.fx k)).add (M.int_mul (S.int_ey hk) (D.fy k))
    refine (h1.add h2).congr_fun (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Le]; ring
  have iBuz : ∀ k < M.n, IntegrableOn (Buz k) (M.T k) := fun k hk => by
    have h1 := (M.int_mul (S.intx k hk) (dx (zh k))).add (M.int_mul (S.inty k hk) (dy (zh k)))
    have h2 := M.int_cont ((S.cont k hk).mul (cZh k))
    refine IntegrableOn.congr_fun ((h1.const_mul (M.a k : ℝ)).add (h2.const_mul (M.c k : ℝ)))
      (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Buz]; ring
  have iFz : ∀ k, IntegrableOn (Fz k) (M.T k) := fun k =>
    M.int_cont (((Poly2.continuous_ev _).mul (Poly2.continuous_ev _)).add
      (((Poly2.continuous_ev _).mul (Poly2.continuous_ev _)).add
        ((Poly2.continuous_ev _).mul (Poly2.continuous_ev _)))).continuousOn
  have iLu : ∀ k < M.n, IntegrableOn (Lu k) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((Poly2.continuous_ev (D.f k)).continuousOn.mul (S.cont k hk))
    have h2 := (M.int_mul (S.intx k hk) (D.fx k)).add (M.int_mul (S.inty k hk) (D.fy k))
    refine (h1.add h2).congr_fun (fun z _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Lu]; ring
  have iP : ∀ k p, IntegrableOn (fun z => Poly2.ev p z) (M.T k) := fun k p =>
    M.int_cont (Poly2.continuous_ev p).continuousOn
  -- 4. Per triangle: `∫ (Lu − Q(u_h) − R) = ∫ Bee − ∫ (Bze − Le) + ∫ (Buz − Fz)`.
  have per : ∀ k < M.n, (∫ z in M.T k, Lu k z) - (intTri (M.goalPoly D k) (M.p k 0) (M.p k 1)
      (M.p k 2) : ℝ) - (intTri (M.restPoly D k) (M.p k 0) (M.p k 1) (M.p k 2) : ℝ) =
      (∫ z in M.T k, Bee k z) - ((∫ z in M.T k, Bze k z) - ∫ z in M.T k, Le k z) +
        ((∫ z in M.T k, Buz k z) - ∫ z in M.T k, Fz k z) := by
    intro k hk
    have a1 : IntegrableOn (fun z => Lu k z - Poly2.ev (M.goalPoly D k) z) (M.T k) :=
      (iLu k hk).sub (iP k _)
    have a2 : IntegrableOn (fun z => Bze k z - Le k z) (M.T k) := (iBze k hk).sub (iLe k hk)
    have a3 : IntegrableOn (fun z => Buz k z - Fz k z) (M.T k) := (iBuz k hk).sub (iFz k)
    have a4 : IntegrableOn (fun z => Bee k z - (Bze k z - Le k z)) (M.T k) := (iBee k hk).sub a2
    rw [← ev_intTri hk h, ← ev_intTri hk h, ← integral_sub (iLu k hk) (iP k _),
      ← integral_sub a1 (iP k _), ← integral_sub (iBze k hk) (iLe k hk),
      ← integral_sub (iBuz k hk) (iFz k), ← integral_sub (iBee k hk) a2, ← integral_add a4 a3]
    refine setIntegral_congr_fun (M.T_meas k) fun z _ => ?_
    rw [gP, rP]
    simp only [Lu, Bee, Bze, Le, Buz, Fz, e, ex, ey, D, Mesh.withDual, U]
    ring
  -- 5. Sum over the triangles: the weak forms make the last two parts vanish.
  have hsum : S.goal D - (M.goalEst D : ℝ) = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bee k z := by
    have e1 : S.goal D - (M.goalEst D : ℝ) = ∑ k ∈ Finset.range M.n, ((∫ z in M.T k, Lu k z) -
        (intTri (M.goalPoly D k) (M.p k 0) (M.p k 1) (M.p k 2) : ℝ) -
        (intTri (M.restPoly D k) (M.p k 0) (M.p k 1) (M.p k 2) : ℝ)) := by
      simp only [goal, Mesh.goalEst, Rat.cast_sum, Rat.cast_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      ring
    rw [e1, Finset.sum_congr rfl fun k hk => per k (Finset.mem_range.1 hk),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    have z1 : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bze k z =
        ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Le k z := wD
    have z2 : ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Buz k z =
        ∑ k ∈ Finset.range M.n, ∫ z in M.T k, Fz k z := wP
    rw [z1, z2]; ring
  -- 6. Each `Bee` is at most a weighted mean of the two energy densities.
  set lam : ℝ := (tz : ℝ) / t
  have hl : 0 < lam := div_pos (by exact_mod_cast htz) (by exact_mod_cast ht)
  have pw : ∀ k < M.n, ∀ z, |Bee k z| ≤ (lam * ((M.a k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) +
      (M.c k : ℝ) * S.e k z ^ 2) + ((M.a k : ℝ) * (Z.ex k z ^ 2 + Z.ey k z ^ 2) +
      (M.c k : ℝ) * Z.e k z ^ 2) / lam) / 2 := by
    intro k hk z
    have ha : (0 : ℝ) < (M.a k : ℝ) := by exact_mod_cast (M.facts h hk).a_pos
    have hc : (0 : ℝ) ≤ (M.c k : ℝ) := by exact_mod_cast (M.facts h hk).c_nonneg
    set p1 := S.ex k z; set p2 := S.ey k z; set p3 := S.e k z
    set q1 := Z.ex k z; set q2 := Z.ey k z; set q3 := Z.e k z
    simp only [Bee]
    exact cross_le hl ha.le hc p1 p2 p3 q1 q2 q3
  -- 7. The bound.
  have eu := S.energy_le h
  have ez := Z.energy_le hd
  have tu2 : S.energy ≤ (t : ℝ) ^ 2 := eu.trans (by exact_mod_cast bu)
  have tz2 : Z.energy ≤ (tz : ℝ) ^ 2 := ez.trans (by exact_mod_cast bz)
  rw [hsum]
  have hb : |∑ k ∈ Finset.range M.n, ∫ z in M.T k, Bee k z| ≤
      (lam * S.energy + Z.energy / lam) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Sol.energy, show Z.energy = ∑ k ∈ Finset.range M.n, ∫ z in M.T k,
        ((M.a k : ℝ) * (Z.ex k z ^ 2 + Z.ey k z ^ 2) + (M.c k : ℝ) * Z.e k z ^ 2) from rfl,
      Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul, ← integral_div, ← integral_add, ← integral_div]
    · refine setIntegral_mono_on (iBee k hk).abs ?_ (M.T_meas k) fun z _ => pw k hk z
      exact (((S.int_En hk).const_mul lam).add ((Z.int_En hk).div_const lam)).div_const 2
    · exact (S.int_En hk).const_mul lam
    · exact (Z.int_En hk).div_const lam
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

end HyperTri

end Englib
