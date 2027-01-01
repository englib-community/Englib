/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetLawGoal.Defs
public import Englib.Core.FiniteElement.TetLaw
public import Englib.Core.FiniteElement.TetGoal

/-!
# A proved range for an average temperature when the conductivity depends on the temperature

`Englib.Core.FiniteElement.TetLaw` bounds the energy of the error. Here the answer is a range for a
*quantity of interest* of the true solution: `Q(u) = Σ ∫ w0 u`, plus `ws` times the average of `u`
on each face that is not fixed. With `w0 = 1 / volume` on some tetrahedra and 0 elsewhere, it is
their average temperature.

**The idea.** A second problem on the same mesh, with `Q` as its load, tells how a small error of
`u_h` changes `Q`. Its conductivity is that of `u_h`, and its load also holds what the change of the
conductivity does to the first flux. Its finite element solution `z_h` corrects the value `Q(u_h)`.
What is left is a product of two errors, or the square of one, so it shrinks with the square of the
size of the tetrahedra (`LawSol.goal_near`). Only the two computed solutions and their balanced
fluxes are used: nothing is assumed about a true solution of the second problem.

Where the curve of a material bends near the computed temperature, a straight line does not follow
it for every error; `ex1` and `ex2` pay for that.

## Main definitions

* `HyperTet.LawGoal`, `HyperTet.LawSol.goal`: the quantity of interest.

## Main statements

* `HyperTet.LawSol.goal_near`: **the quantity is within `goalHalf` of the estimate**.

## Summary

- Contents: ranges for averages on tetrahedra when the conductivity depends on the temperature
- Results: **an average temperature of every solution lies in a range the checker computes exactly**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace ValueLaw

open Table

variable {A : ValueLaw}

/-- **Beyond the interval where the line fits**, the coefficient leaves it at most with the slope
`J`. -/
lemma k_near_far {low lo hi al be dev J d : ℚ} (h : A.ok low = true) (hb : A.bends be J = true)
    (hn : A.near (lo - d) (hi + d) al be dev = true) (hd : 0 ≤ d) (hdev : 0 ≤ dev) {t u : ℝ}
    (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) :
    |(al + be * u : ℝ) - A.k u| ≤ dev + J * max (|u - t| - d) 0 := by
  simp only [bends, ← Bool.decide_and, Bool.and_eq_true] at hb
  obtain ⟨hJ, hc⟩ := hb
  have hJ := of_decide_eq_true hJ
  have hc : A.pts.IsChain fun p q => be - J ≤ sl p q ∧ sl p q ≤ be + J :=
    (isChainB_iff (fun p q : ℚ × ℚ => be - J ≤ sl p q ∧ sl p q ≤ be + J) A.pts).1 hc
  have J0 : (0 : ℝ) ≤ J := by
    have : 0 ≤ J := by linarith [hJ.1, hJ.2]
    exact_mod_cast this
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have dev0 : (0 : ℝ) ≤ dev := by exact_mod_cast hdev
  have m0 := le_max_right (|u - t| - (d : ℝ)) 0
  have m1 := mul_le_mul_of_nonneg_left (le_max_left (|u - t| - (d : ℝ)) 0) J0
  have inside : ∀ x : ℝ, (lo : ℝ) - d ≤ x → x ≤ hi + d → |A.k x - (al + be * x)| ≤ dev :=
    fun x a b => k_near h hn (by push_cast; exact a) (by push_cast; exact b)
  have step : ∀ {x y : ℝ}, x ≤ y → |(A.k y - (al + be * y)) - (A.k x - (al + be * x))| ≤
      (J : ℝ) * (y - x) := by
    intro x y hxy
    have := interp_chord hJ.1 hJ.2 _ (sorted h) hc hxy
    push_cast at this
    have e : (A.k y - (al + be * y)) - (A.k x - (al + be * x)) =
        (interp A.pts y - interp A.pts x) - be * (y - x) := by simp only [k]; ring
    rw [e, abs_le]
    constructor <;> linarith [this.1, this.2]
  rw [abs_sub_comm]
  by_cases c1 : u < lo - d
  · have a := inside (lo - d) le_rfl (by linarith)
    have b := step c1.le
    have c := abs_sub_abs_le_abs_sub (A.k u - (al + be * u)) (A.k (lo - d) - (al + be * (lo - d)))
    rw [abs_sub_comm (A.k u - _)] at c
    have e : (lo : ℝ) - d - u ≤ |u - t| - d := by
      rw [abs_sub_comm]; linarith [le_abs_self (t - u)]
    have := mul_le_mul_of_nonneg_left e J0
    linarith
  by_cases c2 : hi + d < u
  · have a := inside (hi + d) (by linarith) le_rfl
    have b := step c2.le
    have c := abs_sub_abs_le_abs_sub (A.k u - (al + be * u)) (A.k (hi + d) - (al + be * (hi + d)))
    have e : u - ((hi : ℝ) + d) ≤ |u - t| - d := by linarith [le_abs_self (u - t)]
    have := mul_le_mul_of_nonneg_left e J0
    linarith
  · have := inside u (not_lt.1 c1) (not_lt.1 c2)
    have := mul_nonneg J0 m0
    linarith

end ValueLaw

namespace HyperTet

open DivTet PolyTet

namespace Mesh

/-- What faces add when a function meets itself in `exch` is never below 0. -/
lemma exch_self_nonneg (M : Mesh) (h : M.Facts) (v : ℕ → P3 → ℝ) : 0 ≤ M.exch v v := by
  refine Finset.sum_nonneg fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  split_ifs with h3
  · have hp : (0 : ℝ) < M.h x.1 x.2 := ((h hk).face x.2 hi).h_pos h3
    exact integral_nonneg fun t => mul_nonneg (by positivity) (mul_self_nonneg _)
  · exact le_rfl

end Mesh

namespace Adm

variable {M : Mesh} {v : ℕ → P3 → ℝ} {v' : ℕ → P3 → P3 →L[ℝ] ℝ}

/-- What the flux carries through the surface, weighted by `v`. -/
lemma rim_eq (H : Adm M v v') : ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, rim M v x =
    M.inflowOf v - M.exch (fun k => Poly3.ev (M.uh k)) v + faceWork M v := by
  rw [Mesh.inflowOf, Mesh.exch, faceWork, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hk, hi⟩ : x.1 < M.n ∧ x.2 < 4 := by simpa using hx
  by_cases h3 : M.kind x.1 x.2 = 3
  · simp only [rim, h3, ite_true, or_true]
    have cv := H.cont x.1 hk
    have i1 := (M.int_on hi cv).const_mul (2 * (M.inflow x.1 x.2 : ℝ))
    have i2 := (M.int_on hi ((Poly3.continuous_ev (M.uh x.1)).continuousOn.mul cv)).const_mul
      (2 * (M.h x.1 x.2 : ℝ))
    have i4 := M.int_on hi ((M.fmiss_cont x.1 x.2).continuousOn.mul cv)
    simp only [Pi.mul_apply] at i2 i4
    have a := i1.sub i2
    simp only [Pi.sub_def] at a
    rw [← integral_sub i1 i2, ← integral_add a i4, Sd, face, fi]
    refine setIntegral_congr_fun DivTri.T0_meas fun t _ => ?_
    simp only [Mesh.fmiss]
    simp only [Mesh.on, dot, fld]
    ring
  · simp only [rim, h3, ite_false, or_false]; ring

/-- **The load against a test function**, from the balanced flux. -/
lemma work_eq (H : Adm M v v') (h : M.Facts) :
    (∑ k ∈ Finset.range M.n, ∫ w in M.T k, Poly3.ev (M.f k) w * v k w) + M.inflowOf v =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k, ((∑ j, Poly3.ev (M.t k j) w * v' k w (E j)) +
        ((∑ j, ((M.a k : ℝ) * Poly3.ev (der j (M.uh k)) w - Poly3.ev (M.l k j) w) *
          v' k w (E j)) + (M.c k : ℝ) * Poly3.ev (M.uh k) w * v k w))) +
        M.exch (fun k => Poly3.ev (M.uh k)) v - faceWork M v := by
  have iF : ∀ k < M.n, IntegrableOn (fun w => Poly3.ev (M.f k) w * v k w) (M.T k) := fun k hk =>
    M.int_cont ((Poly3.continuous_ev _).continuousOn.mul (H.cont k hk))
  have iD : ∀ k < M.n, IntegrableOn (fun w => (∑ j, Poly3.ev (der j (M.r k j)) w) * v k w +
      ∑ j, Poly3.ev (M.r k j) w * v' k w (E j)) (M.T k) := fun k hk => by
    have h1 := M.int_cont ((H.cont k hk).mul
      (continuous_finsetSum Finset.univ fun j _ =>
        Poly3.continuous_ev (der j (M.r k j))).continuousOn)
    have h2 := M.int_sum fun j => M.int_mul (H.int k hk j) (M.r k j)
    refine IntegrableOn.congr_fun (h1.add h2) (fun w _ => ?_) (M.T_meas k)
    simp only [Pi.add_apply, Pi.mul_apply, Fin.sum_univ_three]; ring
  have hD : ∑ k ∈ Finset.range M.n, ∫ w in M.T k, ((∑ j, Poly3.ev (der j (M.r k j)) w) * v k w +
      ∑ j, Poly3.ev (M.r k j) w * v' k w (E j)) =
        ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, rim M v x := by
    rw [← H.faces_sum h]
    exact Finset.sum_congr rfl fun k hk =>
      H.div_k (Finset.mem_range.1 hk) (h (Finset.mem_range.1 hk))
  have per : ∑ k ∈ Finset.range M.n, ∫ w in M.T k, ((∑ j, Poly3.ev (M.t k j) w * v' k w (E j)) +
      ((∑ j, ((M.a k : ℝ) * Poly3.ev (der j (M.uh k)) w - Poly3.ev (M.l k j) w) *
        v' k w (E j)) + (M.c k : ℝ) * Poly3.ev (M.uh k) w * v k w)) =
      (∑ k ∈ Finset.range M.n, ∫ w in M.T k, Poly3.ev (M.f k) w * v k w) +
        ∑ k ∈ Finset.range M.n, ∫ w in M.T k, ((∑ j, Poly3.ev (der j (M.r k j)) w) * v k w +
          ∑ j, Poly3.ev (M.r k j) w * v' k w (E j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [← integral_add (iF k hk) (iD k hk)]
    refine setIntegral_congr_fun (M.T_meas k) fun w _ => ?_
    have b := (h hk).bal w
    simp only [Mesh.t, Mesh.ev_r, Mesh.ev_sub3, Poly3.ev_smul, Fin.sum_univ_three] at b ⊢
    linear_combination (-(v k w)) * b
  rw [per, hD, H.rim_eq]
  ring

/-- The mismatch of the flux against a test function, as a product of two bounds: on the faces that
exchange, half of the exchange of `v` is enough, and the share of the face counts twice. -/
lemma work_le (H : Adm M v v') (h : M.Facts) {lam : ℝ} (hl : 0 < lam) :
    |(∑ k ∈ Finset.range M.n, ∫ w in M.T k, ∑ j, Poly3.ev (M.t k j) w * v' k w (E j)) -
      faceWork M v| ≤
      (lam * ((∑ k ∈ Finset.range M.n, ∫ w in M.T k, (M.a k : ℝ) * ∑ j, v' k w (E j) ^ 2) +
        M.exch v v / 2) + ((∑ k ∈ Finset.range M.n, (M.volShare k : ℝ)) +
          2 * ∑ k ∈ Finset.range M.n, ((M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 +
            M.faceShare k 3 : ℚ) : ℝ)) / lam) / 2 := by
  have hl0 : lam ≠ 0 := hl.ne'
  have vol : |∑ k ∈ Finset.range M.n, ∫ w in M.T k, ∑ j, Poly3.ev (M.t k j) w * v' k w (E j)| ≤
      (lam * (∑ k ∈ Finset.range M.n, ∫ w in M.T k, (M.a k : ℝ) * ∑ j, v' k w (E j) ^ 2) +
        (∑ k ∈ Finset.range M.n, (M.volShare k : ℝ)) / lam) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have i1 : IntegrableOn (fun w => (M.a k : ℝ) * ∑ j, v' k w (E j) ^ 2) (M.T k) :=
      (M.int_sum fun j => H.sq k hk j).const_mul _
    have i2 : IntegrableOn (M.missq k) (M.T k) := M.int_cont (M.missq_cont k)
    have i3 : IntegrableOn (fun w => ∑ j, Poly3.ev (M.t k j) w * v' k w (E j)) (M.T k) := by
      refine M.int_sum fun j => ?_
      simpa only [mul_comm] using M.int_mul (H.int k hk j) (M.t k j)
    refine abs_integral_le_integral_abs.trans ?_
    rw [M.share_eq (h hk), ← integral_const_mul, ← integral_div,
      ← integral_add (i1.const_mul lam) (i2.div_const lam), ← integral_div]
    refine setIntegral_mono i3.abs (((i1.const_mul lam).add (i2.div_const lam)).div_const 2)
      fun w => ?_
    have ha := (h hk).a_pos
    have hq : M.missq k w = 1 / (M.a k : ℝ) * ∑ j, Poly3.ev (M.t k j) w ^ 2 := rfl
    rw [hq]
    set a : ℝ := (M.a k : ℝ)
    have e1 : (lam * (a * ∑ j, v' k w (E j) ^ 2) +
        (1 / a * ∑ j, Poly3.ev (M.t k j) w ^ 2) / lam) / 2 -
        ∑ j, Poly3.ev (M.t k j) w * v' k w (E j) =
        (∑ j, (Poly3.ev (M.t k j) w - lam * a * v' k w (E j)) ^ 2) / (2 * (lam * a)) := by
      simp only [Fin.sum_univ_three]; field_simp; ring
    have e2 : (lam * (a * ∑ j, v' k w (E j) ^ 2) +
        (1 / a * ∑ j, Poly3.ev (M.t k j) w ^ 2) / lam) / 2 +
        ∑ j, Poly3.ev (M.t k j) w * v' k w (E j) =
        (∑ j, (Poly3.ev (M.t k j) w + lam * a * v' k w (E j)) ^ 2) / (2 * (lam * a)) := by
      simp only [Fin.sum_univ_three]; field_simp; ring
    have f1 : 0 ≤ (∑ j, (Poly3.ev (M.t k j) w - lam * a * v' k w (E j)) ^ 2) / (2 * (lam * a)) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have f2 : 0 ≤ (∑ j, (Poly3.ev (M.t k j) w + lam * a * v' k w (E j)) ^ 2) / (2 * (lam * a)) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith
  have sur : |faceWork M v| ≤ (lam * (M.exch v v / 2) +
      2 * (∑ k ∈ Finset.range M.n, ((M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 +
        M.faceShare k 3 : ℚ) : ℝ)) / lam) / 2 := by
    have e1 : ∑ k ∈ Finset.range M.n,
        ((M.faceShare k 0 + M.faceShare k 1 + M.faceShare k 2 + M.faceShare k 3 : ℚ) : ℝ) =
          ∑ x ∈ Finset.range M.n ×ˢ Finset.range 4, (M.faceShare x.1 x.2 : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      simp [Finset.sum_range_succ]
    rw [e1, Mesh.exch, faceWork]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      Finset.sum_div]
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
      have j2 := (i2.div_const 2).const_mul lam
      have j1 := (i1.const_mul 2).div_const lam
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_div, ← integral_const_mul, ← integral_const_mul, ← integral_div,
        ← integral_add j2 j1, ← integral_div]
      refine setIntegral_mono i3.abs ((j2.add j1).div_const 2) fun t => ?_
      set m := M.fmiss x.1 x.2 (M.on x.1 x.2 t)
      set y := v x.1 (M.on x.1 x.2 t)
      set B : ℝ := (M.h x.1 x.2 : ℝ)
      have e1 : (lam * (2 * B * (y * y) / 2) + 2 * (m ^ 2 / (2 * B)) / lam) / 2 - m * y =
          (m - lam * B * y) ^ 2 / (2 * (lam * B)) := by field_simp; ring
      have e2 : (lam * (2 * B * (y * y) / 2) + 2 * (m ^ 2 / (2 * B)) / lam) / 2 + m * y =
          (m + lam * B * y) ^ 2 / (2 * (lam * B)) := by field_simp; ring
      have f1 : 0 ≤ (m - lam * B * y) ^ 2 / (2 * (lam * B)) := by positivity
      have f2 : 0 ≤ (m + lam * B * y) ^ 2 / (2 * (lam * B)) := by positivity
      rw [abs_le]; constructor <;> linarith
    · simp
  refine (abs_sub _ _).trans ((add_le_add vol sur).trans (le_of_eq ?_))
  ring

end Adm

namespace LawMesh

/-- A linear function of `x` is at most a square and a constant, if the constant is large
enough. -/
lemma young {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b * b ≤ 4 * (a * c)) (x : ℝ) :
    b * x ≤ a * x ^ 2 + c := by
  rcases ha.eq_or_lt with q | q
  · have : b = 0 := by
      rw [← q, zero_mul, mul_zero] at h
      exact mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg _))
    rw [this, ← q]; linarith
  · have : 0 ≤ 4 * a * (a * x ^ 2 + c - b * x) := by nlinarith [sq_nonneg (2 * a * x - b)]
    have := (mul_nonneg_iff_of_pos_left (by positivity)).1 this
    linarith

/-- The cost of a changed coefficient in the second problem, at one point. `p` is the slope of the
error, `e` the error, `K` the true coefficient, `κ` the line in its place at `u_h`, and `B` the
line at the true solution. -/
lemma pay_goal {m lip dev cov θ θ' J d g o δ x1 x2 K κ B e Z2 GG : ℝ} {p z : Fin 3 → ℝ}
    (hκ : |κ - K| ≤ lip * |e| + dev) (hB : |B - K| ≤ dev + J * max (|e| - d) 0)
    (hg : |GG| = g) (hδ : |δ| = o) (hZ : Z2 = ∑ j, z j ^ 2) (hm : 0 < m) (hθ : 0 ≤ θ)
    (hθ' : 0 ≤ θ') (hc : 0 ≤ cov) (hd : 0 ≤ d) (hJ : 0 ≤ J) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2)
    (c1 : lip * lip * Z2 ≤ 4 * (θ * θ) * cov * m) (c2 : dev * dev * Z2 ≤ 4 * θ * m * x2)
    (c3 : o * o ≤ 4 * θ' * cov * x1)
    (c4 : (g * J + o) * (g * J + o) ≤ 4 * θ' * cov * (x1 + g * J * d)) :
    |(κ - K) * ∑ j, z j * p j + (B - K) * GG - δ * e| ≤
      2 * θ * (m * ∑ j, p j ^ 2) + (θ + θ') * (cov * e ^ 2) + (dev * g + x1 + x2) := by
  set P := ∑ j, p j ^ 2 with hP
  set S := ∑ j, z j * p j with hS
  have P0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g0 : 0 ≤ g := hg ▸ abs_nonneg _
  have cs : S ^ 2 ≤ Z2 * P := by rw [hZ]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have a1 : |lip * |e| * S| ≤ θ * m * P + θ * cov * e ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : (lip * |e| * S) ^ 2 = lip * lip * e ^ 2 * S ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    have b1 : lip * lip * e ^ 2 * S ^ 2 ≤ lip * lip * e ^ 2 * (Z2 * P) :=
      mul_le_mul_of_nonneg_left cs (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
    have b2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg (sq_nonneg e) P0)
    nlinarith [sq_nonneg (θ * m * P - θ * cov * e ^ 2)]
  have a2 : |dev * S| ≤ θ * m * P + x2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have b1 : dev * dev * S ^ 2 ≤ dev * dev * (Z2 * P) :=
      mul_le_mul_of_nonneg_left cs (mul_self_nonneg _)
    have b2 := mul_le_mul_of_nonneg_right c2 P0
    nlinarith [sq_nonneg (θ * m * P - x2)]
  have a3 : |(κ - K) * S| ≤ |lip * |e| * S| + |dev * S| := by
    have d0 : 0 ≤ |S| := abs_nonneg _
    calc |(κ - K) * S| = |κ - K| * |S| := abs_mul _ _
      _ ≤ (lip * |e| + dev) * |S| := mul_le_mul_of_nonneg_right hκ d0
      _ = lip * |e| * |S| + dev * |S| := by ring
      _ ≤ |lip * |e| * S| + |dev * S| := by
        rw [abs_mul (lip * |e|), abs_mul dev]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) d0)
          (mul_le_mul_of_nonneg_right (le_abs_self _) d0)
  have q0 : 0 ≤ θ' * cov := mul_nonneg hθ' hc
  have r0 : 0 ≤ g * J := mul_nonneg g0 hJ
  have a4 : g * J * max (|e| - d) 0 + o * |e| ≤ θ' * cov * e ^ 2 + x1 := by
    rw [← sq_abs e]
    rcases le_total (|e| - d) 0 with h | h
    · rw [max_eq_right h, mul_zero, zero_add]
      exact young q0 h1 (by linarith) |e|
    · rw [max_eq_left h]
      have := young (b := g * J + o) (c := x1 + g * J * d) q0
        (add_nonneg h1 (mul_nonneg r0 hd)) (by linarith) |e|
      linarith
  have a5 : |(B - K) * GG| ≤ dev * g + g * J * max (|e| - d) 0 := by
    rw [abs_mul, hg]
    have := mul_le_mul_of_nonneg_right hB g0
    linarith
  have a6 : |δ * e| ≤ o * |e| := by
    rw [abs_mul, hδ]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith

variable (L : LawMesh) (D : LawGoal)

/-- What the checks for the quantity of interest say about one tetrahedron, for real numbers. -/
structure GoalFacts (k : ℕ) : Prop where
  d0 : (0 : ℝ) ≤ D.d k
  J0 : (0 : ℝ) ≤ D.J k
  x1 : (0 : ℝ) ≤ D.ex1 k
  x2 : (0 : ℝ) ≤ D.ex2 k
  m0 : (0 : ℝ) < L.m k
  nu_le : (L.nu k : ℝ) ≤ D.ratio * L.m k
  c1 : (L.lip k : ℝ) * L.lip k * D.Gz2 k ≤ 4 * (D.theta * D.theta) * L.cov k * L.m k
  c2 : (L.dev k : ℝ) * L.dev k * D.Gz2 k ≤ 4 * D.theta * L.m k * D.ex2 k
  c3 : (L.off D k : ℝ) * L.off D k ≤ 4 * D.theta2 * L.cov k * D.ex1 k
  c4 : ((L.absGG D k : ℝ) * D.J k + L.off D k) * (L.absGG D k * D.J k + L.off D k) ≤
    4 * D.theta2 * L.cov k * (D.ex1 k + L.absGG D k * D.J k * D.d k)
  far : ∀ z ∈ L.mesh.T k, ∀ u : ℝ, |((L.al k : ℝ) + L.be k * u) - (L.law k).k u| ≤
    L.dev k + D.J k * max (|u - Poly3.ev (L.uh k) z| - D.d k) 0

/-- The values of `u_h` lie between its smallest and its largest value at the corners. -/
lemma uh_between {k : ℕ} {lo hi : ℚ} (h1 : ∀ i : Fin 4, lo ≤ L.at_ k (L.base.p k i))
    (h2 : ∀ i : Fin 4, L.at_ k (L.base.p k i) ≤ hi) {z : P3} (hz : z ∈ L.mesh.T k) :
    (lo : ℝ) ≤ Poly3.ev (L.uh k) z ∧ Poly3.ev (L.uh k) z ≤ hi := by
  obtain ⟨t, t0, t1, z1, z2, z3⟩ := L.weights hz
  have e : Poly3.ev (L.uh k) z = ∑ i, t i * (L.at_ k (L.base.p k i) : ℝ) := by
    have t1' := t1
    simp only [Fin.sum_univ_four] at t1' z1 z2 z3 ⊢
    rw [uh, ev_lin, z1, z2, z3]
    simp only [at_]
    push_cast
    linear_combination (-(L.c0 k : ℝ)) * t1'
  rw [e]
  constructor
  · calc (lo : ℝ) = ∑ i, t i * (lo : ℝ) := by rw [← Finset.sum_mul, t1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Rat.cast_le.2 (h1 i)) (t0 i)
  · calc _ ≤ ∑ i, t i * (hi : ℝ) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Rat.cast_le.2 (h2 i)) (t0 i)
      _ = hi := by rw [← Finset.sum_mul, t1, one_mul]

lemma goalFacts (h : L.ok = true) (hg : L.goalOk D = true) {k : ℕ} (hk : k < L.base.n) :
    L.GoalFacts D k := by
  simp only [goalOk, Bool.and_eq_true, Par.all_eq, List.all_eq_true, List.mem_range] at hg
  have hg := hg.2 k hk
  simp only [goalCellOk, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hn⟩, hd⟩, h1⟩, h2⟩, hdev⟩, hm⟩, hnu⟩, c1⟩, c2⟩, c3⟩, c4⟩ := hg
  have hJ : 0 ≤ D.J k := by
    simp only [ValueLaw.bends, Bool.and_eq_true, decide_eq_true_eq] at hb
    linarith [hb.1.1, hb.1.2]
  refine ⟨by exact_mod_cast hd, by exact_mod_cast hJ, by exact_mod_cast h1, by exact_mod_cast h2,
    by exact_mod_cast hm,
    by exact_mod_cast hnu, by exact_mod_cast c1, by exact_mod_cast c2, by exact_mod_cast c3,
    by exact_mod_cast c4,
    fun z hz u => ?_⟩
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  simp only [r4, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hn
  have b := L.uh_between (k := k) (lo := min (min (min (min (L.at_ k (L.base.p k 0))
    (L.at_ k (L.base.p k 0))) (L.at_ k (L.base.p k 1))) (L.at_ k (L.base.p k 2)))
      (L.at_ k (L.base.p k 3)))
    (hi := max (max (max (max (L.at_ k (L.base.p k 0)) (L.at_ k (L.base.p k 0)))
      (L.at_ k (L.base.p k 1))) (L.at_ k (L.base.p k 2))) (L.at_ k (L.base.p k 3)))
    (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp) hz
  exact ValueLaw.k_near_far (L.facts h hk).law_ok hb hn hd hdev b.1 b.2

end LawMesh

namespace LawSol

variable {L : LawMesh} (S : LawSol L) (D : LawGoal)

/-- **The quantity of interest** of the true solution: `Σ ∫ w0 u` over the tetrahedra, plus `ws`
times the average of `u` on each face that is not fixed. -/
noncomputable def goal : ℝ :=
  (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (D.w0 k : ℝ) * S.u z) +
    (L.weight D).inflowOf fun _ => S.u

/-- The integral of the square of the slope of the error, weighted by `m`. -/
noncomputable def slopes : ℝ :=
  ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (L.m k : ℝ) * ∑ j, S.ed k j z ^ 2

lemma int_P {k : ℕ} (hk : k < L.base.n) :
    IntegrableOn (fun z => ∑ j, S.ed k j z ^ 2) (L.mesh.T k) :=
  L.mesh.int_sum fun j => S.int_ed2 hk j

lemma int_e2 (r : ℝ) {k : ℕ} (hk : k < L.base.n) :
    IntegrableOn (fun z => r * S.e k z ^ 2) (L.mesh.T k) :=
  (L.mesh.int_cont ((S.e_cont hk).pow 2)).const_mul r

/-- The slopes and the exchange are parts of the size of the error. -/
lemma slopes_le (h : L.ok = true) : S.slopes + L.mesh.exch S.e S.e / 2 ≤ S.size := by
  rw [slopes, size]
  refine add_le_add_left (Finset.sum_le_sum fun k hk => ?_) _
  have hk := Finset.mem_range.1 hk
  have c0 : (0 : ℝ) ≤ L.base.c k := (L.mesh.facts (ok_mesh h) hk).c_nonneg
  refine setIntegral_mono ((S.int_P hk).const_mul _)
    (((S.int_P hk).const_mul _).add (S.int_e2 _ hk)) fun z => ?_
  have := mul_nonneg c0 (sq_nonneg (S.e k z))
  linarith

/-- **The square of the error**, weighted by `cov`, is at most `ratio` times the size. -/
lemma squares_le (h : L.ok = true) (hg : L.goalOk D = true) :
    ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (L.cov k : ℝ) * S.e k z ^ 2 ≤
      D.ratio * (S.slopes + L.mesh.exch S.e S.e / 2) := by
  have hr : (1 : ℝ) ≤ 2 * D.ratio := by
    simp only [LawMesh.goalOk, Bool.and_eq_true, decide_eq_true_eq] at hg
    exact_mod_cast hg.1.2
  have x0 : 0 ≤ L.mesh.exch S.e S.e := L.mesh.exch_self_nonneg (L.mesh.allFacts (ok_mesh h)) _
  have s := S.second_le h
  have i2 : ∀ k < L.base.n, IntegrableOn (fun z => 3 * (L.wd k : ℝ) * S.e k z ^ 2 +
      2 * S.e k z * ∑ j, Poly3.ev (L.wmesh.s k j) z * S.ed k j z) (L.mesh.T k) := by
    intro k hk
    have a := L.mesh.int_sum fun j => L.mesh.int_mul (S.int_ed hk j) (L.wmesh.s k j)
    have b := (a.continuousOn_mul (S.e_cont hk) (L.mesh.T_compact k)).const_mul 2
    refine IntegrableOn.congr_fun ((S.int_e2 (3 * (L.wd k : ℝ)) hk).add b) (fun z _ => ?_)
      (L.mesh.T_meas k)
    simp only [Pi.add_apply, Fin.sum_univ_three]
    ring
  have key : ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (L.cov k : ℝ) * S.e k z ^ 2 ≤
      (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, (3 * (L.wd k : ℝ) * S.e k z ^ 2 +
        2 * S.e k z * ∑ j, Poly3.ev (L.wmesh.s k j) z * S.ed k j z)) + D.ratio * S.slopes := by
    rw [slopes, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have F := L.facts h hk
    have G := L.goalFacts D h hg hk
    have i3 := ((S.int_P hk).const_mul (L.m k : ℝ)).const_mul (D.ratio : ℝ)
    rw [← integral_const_mul, ← integral_add (i2 k hk) i3]
    refine setIntegral_mono_on (S.int_e2 _ hk) ((i2 k hk).add i3) (L.mesh.T_meas k)
      fun z hz => ?_
    have hw := F.covers z hz
    have P0 : 0 ≤ ∑ j, S.ed k j z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have a := mul_le_mul_of_nonneg_right G.nu_le P0
    have sq0 : 0 ≤ ∑ j, (S.e k z * Poly3.ev (L.wmesh.s k j) z + (L.nu k : ℝ) * S.ed k j z) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have b := mul_le_mul_of_nonneg_right hw (sq_nonneg (S.e k z))
    have : 0 ≤ (L.nu k : ℝ) * (3 * (L.wd k : ℝ) * S.e k z ^ 2 + 2 * S.e k z *
        ∑ j, Poly3.ev (L.wmesh.s k j) z * S.ed k j z + (L.nu k : ℝ) * ∑ j, S.ed k j z ^ 2 -
          (L.cov k : ℝ) * S.e k z ^ 2) := by
      simp only [Fin.sum_univ_three] at sq0 b ⊢
      nlinarith
    have := (mul_nonneg_iff_of_pos_left F.nu0).1 this
    linarith
  nlinarith

/-- How far the two fluxes of the second problem are from each other, against the error. -/
noncomputable def fluxGap : ℝ := (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
  ∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z) - Adm.faceWork (L.dual D) (fun k => S.e k)

/-- What is left of the change of the coefficient, at one point. -/
noncomputable def bendGap (k : ℕ) (z : P3) : ℝ :=
  (((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z) - (L.law k).k (S.u z)) *
      ∑ j, (D.Gz k j : ℝ) * S.ed k j z +
    (((L.al k : ℝ) + L.be k * S.u z) - (L.law k).k (S.u z)) * (L.GG D k : ℝ) -
    ((L.be k : ℝ) * L.GG D k - D.r k) * S.e k z

lemma ed_E (k : ℕ) (z : P3) (j : Fin 3) :
    (S.u' z - dP (L.mesh.uh k) z) (E j) = S.ed k j z := by
  simp only [sub_apply, Mesh.dP_der, Pre.ed]

lemma ok_dual (hg : L.goalOk D = true) : (L.dual D).ok = true := by
  simp only [LawMesh.goalOk, Bool.and_eq_true] at hg
  exact (L.dual D).okPar_eq ▸ hg.1.1.1.1

/-- The error is a test function for the second problem. -/
lemma adm_dual (h : L.ok = true) :
    Adm (L.dual D) (fun k => S.e k) (fun k z => S.u' z - dP (L.mesh.uh k) z) :=
  have He := S.adm_e (L.mesh.allFacts (ok_mesh h))
  ⟨He.cont, He.diff, He.int, He.sq, He.shared, He.fixed⟩

lemma cont_K (h : L.ok = true) {k : ℕ} (hk : k < L.base.n) :
    ContinuousOn (fun z => (L.law k).k (S.u z)) (L.mesh.T k) :=
  (ValueLaw.k_continuous (L.facts h hk).law_ok).comp_continuousOn (S.cont k hk)

lemma int_bendGap (h : L.ok = true) {k : ℕ} (hk : k < L.base.n) :
    IntegrableOn (S.bendGap D k) (L.mesh.T k) := by
  have iG : IntegrableOn (fun z => ∑ j, (D.Gz k j : ℝ) * S.ed k j z)
      (L.mesh.T k) := L.mesh.int_sum fun j => (S.int_ed hk j).const_mul _
  have c1 : ContinuousOn (fun z => ((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z) -
      (L.law k).k (S.u z)) (L.mesh.T k) :=
    (continuousOn_const.add (continuousOn_const.mul (Poly3.continuous_ev _).continuousOn)).sub
      (S.cont_K h hk)
  have c2 : ContinuousOn (fun z => (((L.al k : ℝ) + L.be k * S.u z) -
      (L.law k).k (S.u z)) * (L.GG D k : ℝ)) (L.mesh.T k) :=
    ((continuousOn_const.add (continuousOn_const.mul (S.cont k hk))).sub (S.cont_K h hk)).mul
      continuousOn_const
  exact ((iG.continuousOn_mul c1 (L.mesh.T_compact k)).add (L.mesh.int_cont c2)).sub
    (L.mesh.int_cont (continuousOn_const.mul (S.e_cont hk)))

/-- `z_h` is a test function for the model. -/
lemma adm_zh (hg : L.goalOk D = true) : Adm L.mesh (fun k => Poly3.ev ((L.dual D).uh k))
    (fun k z => dP ((L.dual D).uh k) z) := by
  have FD := (L.dual D).allFacts (ok_dual D hg)
  refine ⟨fun k _ => (Poly3.continuous_ev _).continuousOn,
    fun k _ z _ => Poly3.hasFDerivAt_ev _ z, ?_, ?_, ?_, ?_⟩
  · intro k _ j; exact L.mesh.int_cont (dP_cont _ j).continuousOn
  · intro k _ j; exact L.mesh.int_cont ((dP_cont _ j).pow 2).continuousOn
  · intro k hk i hi h0 t _
    exact ((FD hk).face i hi).nbr_uh h0 t
  · intro k hk i hi h2 t _
    exact (((FD hk).face i hi).fix h2 t).trans
      (show Poly3.ev ([] : Poly) (L.mesh.on k i t) = 0 by simp [Poly3.ev])

/-- **By the two problems, only products of errors are left** of the difference between the
quantity of interest and its estimate. -/
lemma goal_eq (h : L.ok = true) (hg : L.goalOk D = true) :
    S.goal D - (L.mesh.goalEst (L.weight D) : ℝ) =
      S.fluxGap D + ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, S.bendGap D k z := by
  set zh : ℕ → Poly := (L.dual D).uh with hzh
  have hdz : ∀ k j z, Poly3.ev (der j (zh k)) z = D.Gz k j := by
    intro k j z
    have : zh k = LawMesh.lin (D.z0 k) (D.Gz k 0) (D.Gz k 1) (D.Gz k 2) := rfl
    rw [this, LawMesh.ev_der_lin]; fin_cases j <;> simp
  -- 1. The second problem, tested with the error, and the model, tested with `z_h`.
  have q1 := (S.adm_dual D h).work_eq ((L.dual D).allFacts (ok_dual D hg))
  have q2 := S.weak _ _ (adm_zh D hg)
  simp only [Mesh.dP_der, ← hzh, hdz] at q2
  -- 2. Integrability of the pieces.
  have cP : ∀ (p : Poly) (k : ℕ), ContinuousOn (Poly3.ev p) (L.mesh.T k) :=
    fun p _ => (Poly3.continuous_ev p).continuousOn
  have iT : ∀ k < L.base.n, IntegrableOn
      (fun z => ∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z) (L.mesh.T k) := fun k hk => by
    refine L.mesh.int_sum fun j => ?_
    simpa only [mul_comm] using L.mesh.int_mul (S.int_ed hk j) ((L.dual D).t k j)
  have iTX : ∀ k < L.base.n, IntegrableOn
      (fun z => ∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z + S.bendGap D k z) (L.mesh.T k) :=
    fun k hk => (iT k hk).add (S.int_bendGap D h hk)
  set A1 : ℕ → P3 → ℝ := fun k z => Poly3.ev ((L.dual D).f k) z * S.e k z with hA1
  set A2 : ℕ → P3 → ℝ := fun k z => ∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z +
    ((∑ j, (((L.dual D).a k : ℝ) * Poly3.ev (der j ((L.dual D).uh k)) z -
      Poly3.ev ((L.dual D).l k j) z) * S.ed k j z) +
        ((L.dual D).c k : ℝ) * Poly3.ev ((L.dual D).uh k) z * S.e k z) with hA2
  set B1 : ℕ → P3 → ℝ := fun k z => (L.law k).k (S.u z) * ∑ j, S.u' z (E j) * (D.Gz k j : ℝ) +
    (L.base.c k : ℝ) * S.u z * Poly3.ev (zh k) z with hB1
  set B2 : ℕ → P3 → ℝ := fun k z => Poly3.ev (L.base.f k) z * Poly3.ev (zh k) z with hB2
  have iA1 : ∀ k < L.base.n, IntegrableOn (A1 k) (L.mesh.T k) := fun k hk =>
    L.mesh.int_cont ((cP _ k).mul (S.e_cont hk))
  have iA2 : ∀ k < L.base.n, IntegrableOn (A2 k) (L.mesh.T k) := fun k hk => by
    have i1 : IntegrableOn (fun z => ∑ j, (((L.dual D).a k : ℝ) *
        Poly3.ev (der j ((L.dual D).uh k)) z - Poly3.ev ((L.dual D).l k j) z) * S.ed k j z)
        (L.mesh.T k) := L.mesh.int_sum fun j => (S.int_ed hk j).continuousOn_mul
      ((continuousOn_const.mul (cP _ k)).sub (cP _ k)) (L.mesh.T_compact k)
    exact (iT k hk).add (i1.add (L.mesh.int_cont
      ((continuousOn_const.mul (cP _ k)).mul (S.e_cont hk))))
  have iB1 : ∀ k < L.base.n, IntegrableOn (B1 k) (L.mesh.T k) := fun k hk => by
    have i1 : IntegrableOn (fun z => ∑ j, S.u' z (E j) * (D.Gz k j : ℝ)) (L.mesh.T k) :=
      L.mesh.int_sum fun j => (S.int k hk j).mul_const _
    exact (i1.continuousOn_mul (S.cont_K h hk) (L.mesh.T_compact k)).add (L.mesh.int_cont
      ((continuousOn_const.mul (S.cont k hk)).mul (cP _ k)))
  have iB2 : ∀ k, IntegrableOn (B2 k) (L.mesh.T k) := fun k =>
    L.mesh.int_cont ((cP _ k).mul (cP _ k))
  have iQ : ∀ k < L.base.n, IntegrableOn (fun z => (D.w0 k : ℝ) * S.u z) (L.mesh.T k) :=
    fun k hk => L.mesh.int_cont (continuousOn_const.mul (S.cont k hk))
  -- 3. Per tetrahedron.
  have hduh : ∀ k j z, Poly3.ev (der j (L.mesh.uh k)) z = L.G k j := by
    intro k j z
    have : L.mesh.uh k = LawMesh.lin (L.c0 k) (L.G k 0) (L.G k 1) (L.G k 2) := rfl
    rw [this, LawMesh.ev_der_lin]; fin_cases j <;> simp
  have hGG : ∀ k, ((L.GG D k : ℚ) : ℝ) = L.G k 0 * D.Gz k 0 + L.G k 1 * D.Gz k 1 +
      L.G k 2 * D.Gz k 2 := by intro k; rw [LawMesh.GG]; push_cast; ring
  have per : ∀ k < L.base.n, (∫ z in L.mesh.T k, (D.w0 k : ℝ) * S.u z) -
      (L.mesh.inOn (L.weight D) k : ℝ) =
      (∫ z in L.mesh.T k, (∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z + S.bendGap D k z)) -
        ((∫ z in L.mesh.T k, A2 k z) - ∫ z in L.mesh.T k, A1 k z) +
          ((∫ z in L.mesh.T k, B1 k z) - ∫ z in L.mesh.T k, B2 k z) := by
    intro k hk
    have a2 : IntegrableOn (fun z => A2 k z - A1 k z) (L.mesh.T k) := (iA2 k hk).sub (iA1 k hk)
    have a3 : IntegrableOn (fun z => B1 k z - B2 k z) (L.mesh.T k) := (iB1 k hk).sub (iB2 k)
    have a4 : IntegrableOn (fun z =>
      (∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z + S.bendGap D k z) -
      (A2 k z - A1 k z)) (L.mesh.T k) := (iTX k hk).sub a2
    rw [L.mesh.inOn_eq (L.weight D) (L.mesh.facts (ok_mesh h) hk),
      ← integral_sub (iQ k hk) (L.mesh.int_inR (L.weight D) k),
      ← integral_sub (iA2 k hk) (iA1 k hk), ← integral_sub (iB1 k hk) (iB2 k),
      ← integral_sub (iTX k hk) a2, ← integral_add a4 a3]
    refine setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => ?_
    have f1 : Poly3.ev ((L.weight D).f k) z = D.w0 k := by
      simp [LawMesh.weight, LawMesh.ev_lin]
    have f2 : ∀ j, Poly3.ev ((L.weight D).l k j) z = 0 := fun j => by
      simp [LawMesh.weight, Poly3.ev]
    have f3 : (L.weight D).uh k = zh k := rfl
    have f4 : (L.dual D).uh k = zh k := rfl
    have f5 : ((L.dual D).a k : ℝ) = L.m k := rfl
    have f6 : ((L.dual D).c k : ℝ) = L.base.c k := rfl
    have f7 : Poly3.ev ((L.dual D).f k) z = D.w0 k - D.r k := by
      simp [LawMesh.dual, LawMesh.ev_lin]
    have f8 : ∀ j, Poly3.ev ((L.dual D).l k j) z =
        D.Gz k j * (L.m k - ((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z)) := fun j => by
      simp only [LawMesh.dual, Poly3.ev_smul, Poly3.ev_add, LawMesh.ev_lin]
      push_cast; ring
    have f9 : ∀ j, S.u' z (E j) = S.ed k j z + L.G k j := fun j => by rw [S.ed_eq]; ring
    have f10 : S.e k z = S.u z - Poly3.ev (L.uh k) z := rfl
    have f11 : L.mesh.uh k = L.uh k := rfl
    have f12 : (L.mesh.a k : ℝ) = L.m k := rfl
    have f13 : (L.mesh.c k : ℝ) = L.base.c k := rfl
    have f14 : L.mesh.f k = L.base.f k := rfl
    simp only [Mesh.inR, bendGap, hA1, hA2, hB1, hB2, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f12,
      f13, f14, hduh, hdz, ev_l, hGG, Fin.sum_univ_three]
    rw [f11]
    ring
  -- 4. Sum over the tetrahedra: the two problems cancel what is not small.
  have hest : (L.mesh.goalEst (L.weight D) : ℝ) =
      (∑ k ∈ Finset.range L.base.n, (L.mesh.inOn (L.weight D) k : ℝ)) +
      (L.weight D).inflowOf (fun k => Poly3.ev (L.mesh.uh k)) +
        L.mesh.inflowOf (fun k => Poly3.ev (zh k)) -
        L.mesh.exch (fun k => Poly3.ev (L.mesh.uh k)) (fun k => Poly3.ev (zh k)) := by
    have hx := L.mesh.exch_poly (L.weight D)
    change L.mesh.exch _ (fun k => Poly3.ev (zh k)) = _ at hx
    rw [L.mesh.inflowOf_poly (D := L.weight D) rfl rfl rfl,
      L.mesh.inflowOf_poly (D := L.mesh) rfl rfl rfl, hx, Mesh.goalEst, Rat.cast_sum]
    change _ = (∑ k ∈ Finset.range L.mesh.n, _) + _ + _ - _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Mesh.goalTet]; push_cast; rfl
  have hDe : (L.weight D).inflowOf (fun k => S.e k) = (L.weight D).inflowOf (fun _ => S.u) -
      (L.weight D).inflowOf (fun k => Poly3.ev (L.mesh.uh k)) :=
    (L.weight D).inflowOf_sub (fun k hk => S.cont k hk) fun k _ => cP _ k
  have x2 : L.mesh.exch (fun k => S.e k) (fun k => Poly3.ev (zh k)) =
      L.mesh.exch (fun _ => S.u) (fun k => Poly3.ev (zh k)) -
        L.mesh.exch (fun k => Poly3.ev (L.mesh.uh k)) fun k => Poly3.ev (zh k) :=
    L.mesh.exch_sub_left (fun k hk => S.cont k hk) (fun k _ => cP _ k) fun k _ => cP _ k
  have x3 := L.mesh.exch_comm (fun k => Poly3.ev (zh k)) (fun k => S.e k)
  have z1 : (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, A1 k z) +
      (L.weight D).inflowOf (fun k => S.e k) =
      (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, A2 k z) +
        L.mesh.exch (fun k => Poly3.ev (zh k)) (fun k => S.e k) -
          Adm.faceWork (L.dual D) (fun k => S.e k) := by
    simp only [S.ed_E] at q1
    exact q1
  have z2 : (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, B1 k z) +
      L.mesh.exch (fun _ => S.u) (fun k => Poly3.ev (zh k)) =
        (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, B2 k z) +
        L.mesh.inflowOf (fun k => Poly3.ev (zh k)) := q2
  have p := Finset.sum_congr rfl fun k hk => per k (Finset.mem_range.1 hk)
  have sTX : ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
      (∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z + S.bendGap D k z) =
      (∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k,
        ∑ j, Poly3.ev ((L.dual D).t k j) z * S.ed k j z) +
        ∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, S.bendGap D k z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk =>
      integral_add (iT k (Finset.mem_range.1 hk)) (S.int_bendGap D h (Finset.mem_range.1 hk))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, sTX] at p
  rw [goal, hest, fluxGap]
  linarith

/-- The fluxes of the second problem cost at most the product of the two bounds. -/
lemma fluxGap_le (h : L.ok = true) (hg : L.goalOk D = true) {t tz : ℚ} (ht : 0 < t)
    (htz : 0 < tz) (bu : L.bound ≤ t ^ 2) (bz : L.goalEta D ≤ tz ^ 2) :
    |S.fluxGap D| ≤ tz * t := by
  have t2 : S.slopes + L.mesh.exch S.e S.e / 2 ≤ (t : ℝ) ^ 2 :=
    (S.slopes_le h).trans ((S.size_le h).trans (by exact_mod_cast bu))
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have tzp : (0 : ℝ) < tz := by exact_mod_cast htz
  set lam : ℝ := (tz : ℝ) / t with hlam
  have hl : 0 < lam := div_pos tzp tp
  have b := (S.adm_dual D h).work_le ((L.dual D).allFacts (ok_dual D hg)) hl
  simp only [S.ed_E] at b
  have e1 : (∑ k ∈ Finset.range (L.dual D).n, ((L.dual D).volShare k : ℝ)) +
      2 * ∑ k ∈ Finset.range (L.dual D).n, (((L.dual D).faceShare k 0 +
        (L.dual D).faceShare k 1 + (L.dual D).faceShare k 2 + (L.dual D).faceShare k 3 : ℚ) :
          ℝ) ≤ (tz : ℝ) ^ 2 := by
    have b1 := (L.dual D).eta2_le_eta2Par
    have b2 : ∑ k ∈ Finset.range (L.dual D).n, ((L.dual D).faceShare k 0 +
        (L.dual D).faceShare k 1 + (L.dual D).faceShare k 2 + (L.dual D).faceShare k 3) ≤
        Par.sum (fun k => HyperTri.Mesh.upBits ((L.dual D).faceShare k 0 +
          (L.dual D).faceShare k 1 + (L.dual D).faceShare k 2 + (L.dual D).faceShare k 3))
            (List.range L.base.n) := by
      rw [Par.sum_range]
      exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _
    have b3 : (L.dual D).eta2 = ∑ k ∈ Finset.range (L.dual D).n, (L.dual D).volShare k +
        ∑ k ∈ Finset.range (L.dual D).n, ((L.dual D).faceShare k 0 +
          (L.dual D).faceShare k 1 + (L.dual D).faceShare k 2 + (L.dual D).faceShare k 3) := by
      rw [Mesh.eta2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Mesh.share]
    have b4 : ∑ k ∈ Finset.range (L.dual D).n, (L.dual D).volShare k +
        2 * ∑ k ∈ Finset.range (L.dual D).n, ((L.dual D).faceShare k 0 +
          (L.dual D).faceShare k 1 + (L.dual D).faceShare k 2 + (L.dual D).faceShare k 3) ≤
            tz ^ 2 := by
      have := bz
      simp only [LawMesh.goalEta] at this
      linarith
    exact_mod_cast b4
  have e2 : (∑ k ∈ Finset.range (L.dual D).n, ∫ z in (L.dual D).T k,
      ((L.dual D).a k : ℝ) * ∑ j, S.ed k j z ^ 2) + (L.dual D).exch S.e S.e / 2 ≤
        (t : ℝ) ^ 2 := t2
  have b' : |S.fluxGap D| ≤ _ := b
  refine b'.trans (le_trans (b := (lam * (t : ℝ) ^ 2 + (tz : ℝ) ^ 2 / lam) / 2) ?_
    (le_of_eq ?_))
  · have := mul_le_mul_of_nonneg_left e2 hl.le
    have := div_le_div_of_nonneg_right e1 hl.le
    linarith
  · rw [hlam]; field_simp; ring

/-- What is left of the change of the coefficient costs at most this. -/
lemma bendGap_le (h : L.ok = true) (hg : L.goalOk D = true) {t : ℚ} (bu : L.bound ≤ t ^ 2) :
    |∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, S.bendGap D k z| ≤
      (2 * D.theta + (D.theta + D.theta2) * D.ratio) * (t : ℝ) ^ 2 + L.goalExtra D := by
  have hg' := hg
  simp only [LawMesh.goalOk, Bool.and_eq_true, decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨⟨hD, hθ⟩, hθ'⟩, hr⟩, -⟩ := hg'
  have θ0 : (0 : ℝ) ≤ D.theta := by exact_mod_cast hθ
  have θ1 : (0 : ℝ) ≤ D.theta2 := by exact_mod_cast hθ'
  have x0 : 0 ≤ L.mesh.exch S.e S.e := L.mesh.exch_self_nonneg (L.mesh.allFacts (ok_mesh h)) _
  have t2 : S.slopes + L.mesh.exch S.e S.e / 2 ≤ (t : ℝ) ^ 2 :=
    (S.slopes_le h).trans ((S.size_le h).trans (by exact_mod_cast bu))
  have vol : ∀ k < L.base.n, ∀ r : ℚ, ((L.vol k * r : ℚ) : ℝ) =
      ∫ _ in L.mesh.T k, (r : ℝ) := by
    intro k hk r
    rw [Rat.cast_mul, LawMesh.vol, L.mesh.mulOn_eq (L.mesh.facts (ok_mesh h) hk),
      ← integral_mul_const]
    refine setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => ?_
    simp [Poly3.ev, Poly2.ev, Poly.ev]
  set y : ℕ → ℚ := fun k => L.dev k * L.absGG D k + D.ex1 k + D.ex2 k with hy
  have s1 : |∑ k ∈ Finset.range L.base.n, ∫ z in L.mesh.T k, S.bendGap D k z| ≤
      2 * D.theta * S.slopes + (D.theta + D.theta2) * (∑ k ∈ Finset.range L.base.n,
        ∫ z in L.mesh.T k, (L.cov k : ℝ) * S.e k z ^ 2) +
        ((∑ k ∈ Finset.range L.base.n, L.vol k * y k : ℚ) : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [slopes, Finset.mul_sum, Finset.mul_sum, Rat.cast_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have F := L.facts h hk
    have Gf := L.goalFacts D h hg hk
    have j1 := ((S.int_P hk).const_mul (L.m k : ℝ)).const_mul (2 * (D.theta : ℝ))
    have j2 := (S.int_e2 (L.cov k : ℝ) hk).const_mul ((D.theta : ℝ) + D.theta2)
    have j3 : IntegrableOn (fun _ : P3 => (y k : ℝ)) (L.mesh.T k) :=
      L.mesh.int_cont continuousOn_const
    have j12 := j1.add j2
    simp only [Pi.add_def] at j12
    refine abs_integral_le_integral_abs.trans ?_
    rw [vol k hk, ← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2,
      ← integral_add j12 j3]
    refine setIntegral_mono_on (S.int_bendGap D h hk).abs (j12.add j3) (L.mesh.T_meas k)
      fun z hz => ?_
    have hκ : |((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z) - (L.law k).k (S.u z)| ≤
        (L.lip k : ℝ) * |S.e k z| + L.dev k := by
      have a := F.near z hz
      have b := ValueLaw.k_lip F.law_ok F.gentle F.lip0 (Poly3.ev (L.uh k) z) (S.u z)
      have c : |Poly3.ev (L.uh k) z - S.u z| = |S.e k z| := abs_sub_comm _ _
      rw [c] at b
      have t := abs_sub_le ((L.al k : ℝ) + L.be k * Poly3.ev (L.uh k) z)
        ((L.law k).k (Poly3.ev (L.uh k) z)) ((L.law k).k (S.u z))
      rw [abs_sub_comm _ ((L.law k).k (Poly3.ev (L.uh k) z))] at t
      linarith
    have hZ : ((D.Gz2 k : ℚ) : ℝ) = ∑ j, (D.Gz k j : ℝ) ^ 2 := by
      rw [LawGoal.Gz2, Fin.sum_univ_three]; push_cast; ring
    have hg1 : |((L.GG D k : ℚ) : ℝ)| = (L.absGG D k : ℝ) := by
      rw [LawMesh.absGG, Rat.cast_max, Rat.cast_neg]; rfl
    have hδ : |(L.be k : ℝ) * L.GG D k - D.r k| = (L.off D k : ℝ) := by
      simp only [LawMesh.off]; push_cast; rfl
    have key := LawMesh.pay_goal (p := fun j => S.ed k j z) hκ (Gf.far z hz (S.u z)) hg1 hδ
      hZ Gf.m0 θ0 θ1 F.cov0 Gf.d0 Gf.J0 Gf.x1 Gf.x2 Gf.c1 Gf.c2 Gf.c3 Gf.c4
    refine key.trans (le_of_eq ?_)
    simp only [hy]
    push_cast
    ring
  have s2 := S.squares_le D h hg
  have s3 : ((∑ k ∈ Finset.range L.base.n, L.vol k * y k : ℚ) : ℝ) ≤ L.goalExtra D := by
    have : ∑ k ∈ Finset.range L.base.n, L.vol k * y k ≤ L.goalExtra D := by
      rw [LawMesh.goalExtra, Par.sum_range]
      exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _
    exact_mod_cast this
  have r0 : (0 : ℝ) ≤ D.ratio := by
    have : (1 : ℝ) ≤ 2 * D.ratio := by exact_mod_cast hr
    linarith
  have s4 : ∑ k ∈ Finset.range L.base.n,
      ∫ z in L.mesh.T k, (L.cov k : ℝ) * S.e k z ^ 2 ≤ D.ratio * (t : ℝ) ^ 2 :=
    s2.trans (mul_le_mul_of_nonneg_left t2 r0)
  have s5 : S.slopes ≤ (t : ℝ) ^ 2 := by linarith
  have s6 := mul_le_mul_of_nonneg_left s4 (add_nonneg θ0 θ1)
  have s7 := mul_le_mul_of_nonneg_left s5 (mul_nonneg zero_le_two θ0)
  linarith

/-- **The quantity of interest is within `goalHalf` of the estimate**: for every solution `u` of
the model with coefficients that depend on `u`, if the bound on its error is at most `t²` and that
of the second problem at most `t_z²`. -/
theorem goal_near (h : L.ok = true) (hg : L.goalOk D = true) {t tz : ℚ} (ht : 0 < t)
    (htz : 0 < tz) (bu : L.bound ≤ t ^ 2) (bz : L.goalEta D ≤ tz ^ 2) :
    |S.goal D - (L.mesh.goalEst (L.weight D) : ℝ)| ≤ L.goalHalf D t tz := by
  rw [S.goal_eq D h hg]
  refine (abs_add_le _ _).trans ((add_le_add (S.fluxGap_le D h hg ht htz bu bz)
    (S.bendGap_le D h hg bu)).trans (le_of_eq ?_))
  rw [LawMesh.goalHalf]
  push_cast
  ring

end LawSol

end HyperTet

end Englib
