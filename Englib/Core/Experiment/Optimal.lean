/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Experiment
public import Englib.Core.Experiment.Optimal.Defs
public import Englib.Core.Poly.Multi
public import Englib.Core.QuadForm.Convex
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# How far a plan of tests is from the best one

A linear model `y = Σ_a β_a f_a(x)` is to be fitted, and the tests may be made at any point `x` of a
domain. Which points teach the most? The *information matrix* of a plan is
`M = Σ_i w_i f(x_i) f(x_i)ᵀ`, where `w_i` is the share of the tests made at `x_i`. The variances of
the estimates are those of `M⁻¹` times `s / N`, for `N` tests of variance `s`. A *D-optimal* plan
has the greatest determinant of `M` (the smallest region of uncertainty for all the coefficients
together); a *G-optimal* plan has the smallest greatest value of `f(x)ᵀ M⁻¹ f(x)` on the domain (the
smallest variance of the fitted value where it is worst).

To find the best plan is a search over all plans. To check that a plan is close to the best, one
number is enough: the greatest value `d` of `f(x)ᵀ M⁻¹ f(x)` on the domain. For `p` terms, no plan
on the domain has a determinant above `det M · (d / p)^p`. This is the useful half of the
*equivalence theorem* of Kiefer and Wolfowitz.

## Main definitions

* `Optimal.infoR T w f`: the information matrix of any plan, with real points and shares.
* `Optimal.Problem.set`: the domain, as a set of real points.
* `Optimal.Problem.M`: the information matrix of the checked plan.

## Main statements

* `Optimal.det_le_of_trace_le`: for `M` with inverse `G` and any `M'`, both positive semidefinite,
  **`det M' ≤ det M · (d / p)^p` if the trace of `G M'` is at most `d`**.
* `Optimal.div_ge_exp`: `exp (1 - d / p) ≤ p / d`: the bound here is never worse than the usual one
  with the exponential.
* `Optimal.Problem.spread_le`: **`f(x)ᵀ M⁻¹ f(x) ≤ p / e` at every point of the domain**, for the
  claimed efficiency `e`.
* `Optimal.Problem.det_le`: **no plan on the domain, whatever its points and shares, has
  `det M' · e^p` above `det M`**: the D-efficiency is at least `e`.
* `Optimal.Problem.exists_spread_ge`: **every plan on the domain that can fit the model has a point
  where `f(x)ᵀ M'⁻¹ f(x)` is at least `p`**: the G-efficiency of the checked plan is at least `e`.
* `Optimal.nonnegOn_sound`: a polynomial that passes the test on a box is not negative there.

## Implementation notes

A plan is any finite list of points with shares that sum to 1. A plan with a whole number of tests
at each point is a special case, so the best plan with `N` tests is not better than this bound; it
may be worse.

The domain is a list of points, or a box. On a box, the polynomial `p - e f(x)ᵀ M⁻¹ f(x)` must have
no negative coefficient in the powers of the distances to the ends of each interval (the
coefficients of Bernstein, up to positive factors), in each cell. Variables that appear with even
powers only are first replaced by their squares: symmetric plans then often need no cut at all.

## References

* Y. Huang, K. Li, A. Mandal, J. Yang, *ForLion: a new algorithm for D-optimal designs under
  general parametric statistical models with mixed factors*, Statistics and Computing 34 (2024),
  <https://doi.org/10.1007/s11222-024-10465-x>, <https://arxiv.org/abs/2309.09367>: Theorem 4
  states the equivalence theorem.

## Tags

optimal design, D-optimal, G-optimal, efficiency, equivalence theorem, information matrix,
response surface, Bernstein

## Summary

- Contents: a plan of tests (points and shares) for a linear model with polynomial terms, on a list
  of points or on a box
- Results: **a lower bound on its D-efficiency and G-efficiency against every plan on the domain,
  from the greatest variance of the fitted value**
-/

@[expose] public section

open Finset Matrix
open scoped MatrixOrder

namespace Englib

namespace Optimal

open Experiment

/-! ### The bound -/

section Bound

variable {p : Type} [Fintype p] [DecidableEq p]

omit [DecidableEq p] in
/-- The mean of numbers that are not negative bounds their product: if the sum is at most
`t · n`, the product of the `n` numbers is at most `t^n`. -/
theorem prod_le_pow {l : p → ℝ} (h0 : ∀ i, 0 ≤ l i) {t : ℝ} (ht : 0 < t)
    (h : ∑ i, l i ≤ t * Fintype.card p) : ∏ i, l i ≤ t ^ Fintype.card p := by
  have h1 : ∀ i, l i ≤ t * Real.exp (l i / t - 1) := fun i => by
    have := Real.add_one_le_exp (l i / t - 1)
    rw [sub_add_cancel, div_le_iff₀ ht] at this
    linarith
  refine (Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => h1 i).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.card_univ]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sub_nonpos, div_le_iff₀ ht]
  linarith

/-- **The determinant from the trace**: `M` and `M'` positive semidefinite, `G M = 1`, and the trace
of `G M'` at most `d`. Then `det M' ≤ det M · (d / p)^p`, for matrices of size `p`. -/
theorem det_le_of_trace_le {M M' G : Matrix p p ℝ} (hM : M.PosSemidef) (hG : G * M = 1)
    (hM' : M'.PosSemidef) {d : ℝ} (hd : 0 < d) [Nonempty p] (ht : (G * M').trace ≤ d) :
    M'.det ≤ M.det * (d / Fintype.card p) ^ Fintype.card p := by
  have hGi : G = M⁻¹ := (Matrix.inv_eq_left_inv hG).symm
  have hG0 : G.PosSemidef := hGi ▸ hM.inv
  set S := CFC.sqrt G with hS
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG0.nonneg
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hN : (S * M' * S).PosSemidef := by
    have h := hM'.mul_mul_conjTranspose_same S
    rwa [hSh] at h
  have hdet : (S * M' * S).det = G.det * M'.det := by
    rw [← hSS]; simp only [Matrix.det_mul]; ring
  have htr : (S * M' * S).trace = (G * M').trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSS]
  have hc : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have h1 : (S * M' * S).det ≤ (d / Fintype.card p) ^ Fintype.card p := by
    rw [hN.isHermitian.det_eq_prod_eigenvalues]
    refine prod_le_pow (fun i => hN.eigenvalues_nonneg i) (by positivity) ?_
    rw [div_mul_cancel₀ _ hc.ne']
    have := hN.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at this
    simpa [this] using ht
  have h2 : M.det * G.det = 1 := by rw [mul_comm, ← Matrix.det_mul, hG, Matrix.det_one]
  calc M'.det = M.det * (S * M' * S).det := by rw [hdet, ← mul_assoc, h2, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hM.det_nonneg

omit [Fintype p] [DecidableEq p] in
/-- The bound `p / d` is at least the usual `exp (1 - d / p)`. -/
theorem div_ge_exp {n d : ℝ} (hn : 0 < n) (hd : 0 < d) : Real.exp (1 - d / n) ≤ n / d := by
  have h := Real.add_one_le_exp (d / n - 1)
  rw [sub_add_cancel] at h
  rw [show 1 - d / n = -(d / n - 1) by ring, Real.exp_neg, ← inv_div d n]
  exact inv_anti₀ (by positivity) h

/-- **The information matrix** of the plan with the points `T i` and the shares `w i`, for the terms
`f`. -/
noncomputable def infoR {ι X : Type} [Fintype ι] (T : ι → X) (w : ι → ℝ) (f : p → X → ℝ) :
    Matrix p p ℝ :=
  fun a b => ∑ i, w i * (f a (T i) * f b (T i))

omit [Fintype p] [DecidableEq p] in
theorem infoR_eq {ι X : Type} [Fintype ι] (T : ι → X) (w : ι → ℝ) (f : p → X → ℝ) :
    infoR T w f = ∑ i, w i • vecMulVec (fun a => f a (T i)) (fun a => f a (T i)) := by
  ext a b
  simp [infoR, Matrix.sum_apply, vecMulVec_apply]

omit [Fintype p] [DecidableEq p] in
theorem posSemidef_infoR {ι X : Type} [Fintype ι] {T : ι → X} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : p → X → ℝ) : (infoR T w f).PosSemidef := by
  rw [infoR_eq]
  exact posSemidef_sum _ fun i _ =>
    (by simpa using posSemidef_vecMulVec_self_star (R := ℝ) fun a => f a (T i) :
      (vecMulVec (fun a => f a (T i)) fun a => f a (T i)).PosSemidef).smul (hw i)

omit [DecidableEq p] in
/-- The trace of `G M'` is the mean of `f(x)ᵀ G f(x)` over the plan. -/
theorem trace_mul_infoR {ι X : Type} [Fintype ι] (G : Matrix p p ℝ) (T : ι → X) (w : ι → ℝ)
    (f : p → X → ℝ) :
    (G * infoR T w f).trace = ∑ i, w i * quadForm G fun a => f a (T i) := by
  simp only [infoR_eq, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, quadForm, dotProduct_comm]

end Bound

/-! ### Polynomials on a box -/

/-- The value `Σ_j l_j t^j u^(n-j)` of the list `l` of `n + 1` coefficients. -/
noncomputable def hev (t u : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: l => c * u ^ l.length + t * hev t u l

theorem hev_append_zero (t u : ℝ) : ∀ l : List ℚ, hev t u (l ++ [0]) = u * hev t u l
  | [] => by simp [hev]
  | c :: l => by simp [hev, hev_append_zero t u l, pow_succ]; ring

theorem hev_smul (t u : ℝ) (a : ℚ) : ∀ l : List ℚ, hev t u (l.map (a * ·)) = a * hev t u l
  | [] => by simp [hev]
  | c :: l => by simp [hev, hev_smul t u a l]; ring

theorem hev_add (t u : ℝ) : ∀ l m : List ℚ, l.length = m.length →
    hev t u (l.zipWith (· + ·) m) = hev t u l + hev t u m
  | [], [], _ => by simp [hev]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: l, d :: m, h => by
    have h' : l.length = m.length := by simpa using h
    simp only [List.zipWith_cons_cons, hev, hev_add t u l m h', List.length_zipWith, h', min_self]
    push_cast; ring

theorem length_step (a b : ℚ) (l : List ℚ) : (step a b l).length = l.length + 1 := by
  simp [step]

theorem hev_step (t u : ℝ) (a b : ℚ) (l : List ℚ) :
    hev t u (step a b l) = (a * u + b * t) * hev t u l := by
  rw [step, hev_add _ _ _ _ (by simp), hev_append_zero, hev_smul]
  simp only [hev, hev_smul]
  push_cast; ring

theorem times_step (t u : ℝ) (a b : ℚ) (l : List ℚ) : ∀ n,
    (times (step a b) n l).length = l.length + n ∧
      hev t u (times (step a b) n l) = (a * u + b * t) ^ n * hev t u l
  | 0 => by simp [times]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := times_step t u a b l n
    refine ⟨by rw [times, length_step, h1]; ring, ?_⟩
    rw [times, hev_step, h2, pow_succ]; ring

theorem powRow_spec {t u : ℝ} (hu : u + t = 1) (n : ℕ) (a b : ℚ) {e : ℕ} (he : e ≤ n) :
    (powRow n a b e).length = n + 1 ∧
      hev t u (powRow n a b e) = (a * u + b * t) ^ e := by
  obtain ⟨h1, h2⟩ := times_step t u a b [1] e
  obtain ⟨h3, h4⟩ := times_step t u 1 1 (times (step a b) e [1]) (n - e)
  refine ⟨by rw [powRow, h3, h1]; simp; omega, ?_⟩
  rw [powRow, h4, h2]
  simp [hev, hu]

theorem hev_eq_sum (t u : ℝ) : ∀ l : List ℚ,
    hev t u l = ∑ j ∈ range l.length, (l.getD j 0 : ℝ) * (t ^ j * u ^ (l.length - 1 - j))
  | [] => by simp [hev]
  | c :: l => by
    rw [hev, hev_eq_sum t u l, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) (by simp)
    have : l.length + 1 - 1 - (j + 1) = l.length - 1 - j := by omega
    rw [this, List.getD_cons_succ, pow_succ]
    ring

theorem ev_addTerm (t : ℚ × List ℕ) (x : ℕ → ℝ) : ∀ p : MvPoly,
    MvPoly.ev (addTerm t p) x = t.1 * MvPoly.mono t.2 x + MvPoly.ev p x
  | [] => by simp [addTerm, MvPoly.ev]
  | s :: p => by
    unfold addTerm
    split_ifs with h
    · rw [MvPoly.ev_cons, MvPoly.ev_cons, h]; push_cast; ring
    · rw [MvPoly.ev_cons, MvPoly.ev_cons, ev_addTerm t x p]; ring

/-- Collecting the terms does not change the value. -/
theorem ev_collect (p : MvPoly) (x : ℕ → ℝ) : MvPoly.ev (collect p) x = MvPoly.ev p x := by
  have : ∀ (p q : MvPoly), MvPoly.ev (p.foldl (fun q t => if t.1 = 0 then q else addTerm t q) q) x =
      MvPoly.ev q x + MvPoly.ev p x := by
    intro p
    induction p with
    | nil => intro q; simp [MvPoly.ev]
    | cons t p ih =>
      intro q
      rw [List.foldl_cons, ih, MvPoly.ev_cons]
      split_ifs with h
      · simp [h]
      · rw [ev_addTerm]; ring
  rw [collect, this]
  simp [MvPoly.ev]

theorem le_foldl_max (f : ℚ × List ℕ → ℕ) : ∀ (p : MvPoly) (n : ℕ),
    n ≤ p.foldl (fun n t => max n (f t)) n ∧ ∀ t ∈ p, f t ≤ p.foldl (fun n t => max n (f t)) n
  | [], n => by simp
  | s :: p, n => by
    obtain ⟨h1, h2⟩ := le_foldl_max f p (max n (f s))
    refine ⟨(le_max_left _ _).trans h1, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (le_max_right _ _).trans h1
    · exact h2 t ht

theorem mono_head (e : List ℕ) (x : ℕ → ℝ) :
    MvPoly.mono e x = x 0 ^ e.headD 0 * MvPoly.mono e.tail (fun i => x (i + 1)) := by
  cases e <;> simp [MvPoly.mono]

theorem mono_zeros : ∀ (e : List ℕ) (x : ℕ → ℝ), (e.all (· == 0)) = true → MvPoly.mono e x = 1
  | [], _, _ => rfl
  | k :: e, x, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [MvPoly.mono, h.1, mono_zeros e _ h.2]

theorem ev_sum_rows (p : MvPoly) (n : ℕ) (c : ℕ → ℚ × List ℕ → ℚ) (g : ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), g j * MvPoly.ev (p.map fun t => (t.1 * c j t, t.2.tail)) x =
      (p.map fun t => (t.1 : ℝ) * (∑ j ∈ range (n + 1), (c j t : ℝ) * g j) *
        MvPoly.mono t.2.tail x).sum := by
  induction p with
  | nil => simp [MvPoly.ev]
  | cons t p ih =>
    simp only [List.map_cons, MvPoly.ev_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring

/-- The points of a box: each coordinate is in its interval. -/
def InBox (B : List (ℚ × ℚ)) (x : ℕ → ℝ) : Prop :=
  ∀ j < B.length, ((B.getD j (0, 0)).1 : ℝ) ≤ x j ∧ x j ≤ (B.getD j (0, 0)).2

/-- **The test is sufficient**: a polynomial that passes `nonnegOn` is not negative on the box. -/
theorem nonnegOn_sound : ∀ (B : List (ℚ × ℚ)) (p : MvPoly), nonnegOn B p = true →
    ∀ x, InBox B x → 0 ≤ MvPoly.ev p x
  | [], p, h, x, _ => by
    simp only [nonnegOn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have h1 : MvPoly.ev p x = (((p.map (·.1)).sum : ℚ) : ℝ) := by
      rw [MvPoly.ev, Rat.cast_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      simp [mono_zeros t.2 x (List.all_eq_true.2 (h.1 t ht))]
    rw [h1]; exact_mod_cast h.2
  | (a, b) :: r, p, h, x, hx => by
    have h0 := hx 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    obtain ⟨u, t, hu, ht, hut, he⟩ : (x 0) ∈ segment ℝ (a : ℝ) b :=
      Icc_subset_segment ⟨h0.1, h0.2⟩
    simp only [smul_eq_mul] at he
    have hr : InBox r fun i => x (i + 1) := fun j hj => by
      simpa using hx (j + 1) (by simpa using hj)
    simp only [nonnegOn, List.all_eq_true, List.mem_range] at h
    set n := headDeg p with hn
    have hdeg : ∀ t ∈ p, t.2.headD 0 ≤ n := (le_foldl_max (fun t => t.2.headD 0) p 0).2
    have key : MvPoly.ev p x = ∑ j ∈ range (n + 1), (t ^ j * u ^ (n - j)) *
        MvPoly.ev (p.map fun s => (s.1 * (powRow n a b (s.2.headD 0)).getD j 0, s.2.tail))
          (fun i => x (i + 1)) := by
      rw [ev_sum_rows p n (fun j s => (powRow n a b (s.2.headD 0)).getD j 0), MvPoly.ev]
      refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
      obtain ⟨h1, h2⟩ := powRow_spec hut n a b (hdeg s hs)
      rw [mono_head, ← he, mul_comm u, mul_comm t, ← h2, hev_eq_sum, h1]
      simp only [Nat.add_sub_cancel]
      ring
    rw [key]
    refine Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) ?_
    have h3 := nonnegOn_sound r _ (h j (Finset.mem_range.1 hj)) _ hr
    rw [ev_collect] at h3
    refine h3.trans_eq (congrArg (MvPoly.ev · _) (List.map_congr_left fun s hs => ?_))
    have hd := Nat.lt_succ_iff.2 (hdeg s hs)
    generalize s.2.headD 0 = e at hd
    have : ((List.range (n + 1)).toArray.map (powRow n a b)).getD e [] = powRow n a b e := by
      simp [Array.getD_eq_getD_getElem?, hd]
    rw [this]

theorem Cells.sound (p : MvPoly) : ∀ (c : Cells) (B : List (ℚ × ℚ)), c.ok p B = true →
    ∀ x, InBox B x → 0 ≤ MvPoly.ev p x
  | .leaf, B, h, x, hx => nonnegOn_sound B p h x hx
  | .cut j v l r, B, h, x, hx => by
    simp only [Cells.ok, Bool.and_eq_true] at h
    have key : ∀ c : ℚ × ℚ, (j < B.length → (c.1 : ℝ) ≤ x j ∧ x j ≤ c.2) →
        InBox (B.set j c) x := by
      intro c hc i hi
      rw [List.length_set] at hi
      by_cases hij : j = i
      · subst hij
        simpa [List.getD_eq_getElem?_getD, List.getElem?_set, hi] using hc hi
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_set, hij] using hx i hi
    rcases le_total (x j) v with hv | hv
    · exact Cells.sound p l _ h.1 x (key _ fun hj => ⟨(hx j hj).1, hv⟩)
    · exact Cells.sound p r _ h.2 x (key _ fun hj => ⟨hv, (hx j hj).2⟩)

/-! ### Squares -/

/-- The variable, or its square where the flag is set. -/
noncomputable def sqVar (S : List Bool) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if S.getD j false then x j ^ 2 else x j

theorem mono_halve : ∀ (S : List Bool) (e : List ℕ) (x : ℕ → ℝ),
    (∀ j, S.getD j false = true → e.getD j 0 % 2 = 0) →
      MvPoly.mono (halve S e) (sqVar S x) = MvPoly.mono e x
  | _, [], x, _ => by simp [halve, MvPoly.mono]
  | [], k :: e, x, _ => by
    simp only [halve]
    congr 1
  | s :: S, k :: e, x, h => by
    have ih := mono_halve S e (fun i => x (i + 1)) fun j hj => by
      simpa using h (j + 1) (by simpa using hj)
    have hS : (fun i => sqVar (s :: S) x (i + 1)) = sqVar S fun i => x (i + 1) := by
      funext i; simp [sqVar]
    simp only [halve, MvPoly.mono, hS, ih]
    congr 1
    cases s with
    | false => simp [sqVar]
    | true =>
      have h0 : k % 2 = 0 := by simpa using h 0 (by simp)
      simp only [ite_true, sqVar, List.getD_cons_zero, ← pow_mul]
      congr 1; omega

theorem sqRange_mem {c : ℚ × ℚ} {v : ℝ} (h : (c.1 : ℝ) ≤ v ∧ v ≤ c.2) :
    ((sqRange c).1 : ℝ) ≤ v ^ 2 ∧ v ^ 2 ≤ (sqRange c).2 := by
  obtain ⟨h1, h2⟩ := h
  unfold sqRange
  split_ifs with h3 h4
  · have h3 : (0 : ℝ) ≤ c.1 := by exact_mod_cast h3
    push_cast
    constructor <;> nlinarith
  · have h4 : (c.2 : ℝ) ≤ 0 := by exact_mod_cast h4
    push_cast
    constructor <;> nlinarith
  · push_cast
    refine ⟨by positivity, ?_⟩
    rcases le_total 0 v with hv | hv
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

theorem inBox_sqBox {S : List Bool} {B : List (ℚ × ℚ)} (hS : S.length = B.length) {x : ℕ → ℝ}
    (hx : InBox B x) : InBox (sqBox S B) (sqVar S x) := by
  intro j hj
  have hj' : j < B.length := by simpa [sqBox, hS] using hj
  have hjS : j < S.length := hS ▸ hj'
  have h := hx j hj'
  simp only [sqBox, sqVar, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hjS, Option.getD_some] at h ⊢
  cases S[j] with
  | false => simpa using h
  | true => simpa using sqRange_mem h

/-! ### What the check means -/

/-- The value of a term at a point with exact levels, as a real polynomial. -/
theorem val_eq_mono : ∀ (t : Term) (l : List ℚ),
    ((t.val l : ℚ) : ℝ) = MvPoly.mono t fun i => (l.getD i 0 : ℝ)
  | [], l => by simp [Term.val, MvPoly.mono]
  | k :: e, l => by
    have hp : ∀ (v : ℚ) (k : ℕ), powQ v k = v ^ k := by
      intro v k
      induction k with
      | zero => simp [powQ]
      | succ k ih => rw [powQ, ih, pow_succ']
    rw [Term.val, MvPoly.mono, hp]
    push_cast
    rw [val_eq_mono e l.tail]
    cases l <;> simp

namespace Problem

variable {P : Problem}

/-- The terms of the model at a real point. -/
noncomputable def f (P : Problem) (a : Fin P.model.size) (x : ℕ → ℝ) : ℝ :=
  MvPoly.mono (P.model.getD a []) x

/-- The point of a test, with real levels. -/
noncomputable def point (l : List ℚ) : ℕ → ℝ := fun i => (l.getD i 0 : ℝ)

/-- **The domain** as a set of real points: the points listed, or the box. -/
def set (P : Problem) : Set (ℕ → ℝ) :=
  match P.domain with
  | .points l => {x | ∃ y ∈ l, x = point y}
  | .box B _ => {x | InBox B x}

/-- **The information matrix of the plan.** -/
noncomputable def M (P : Problem) : Matrix (Fin P.model.size) (Fin P.model.size) ℝ :=
  infoR (fun i : Fin P.tests.size => point (P.tests.getD i []))
    (fun i => (P.weights.getD i 0 : ℝ)) P.f

/-- Its inverse. -/
noncomputable def GR (P : Problem) : Matrix (Fin P.model.size) (Fin P.model.size) ℝ :=
  fun a b => (P.G a b : ℝ)

theorem entryQ_infoTable (X : Array (Array ℚ)) (a b : Fin P.model.size) :
    entryQ (P.infoTable X) a b = P.info X a b := by
  simp [entryQ, infoTable, Array.getD_eq_getD_getElem?]

theorem parts (h : P.check = true) : 0 < P.model.size ∧ 0 < P.eff ∧
    (∀ i : Fin P.tests.size, 0 ≤ P.weights.getD i 0) ∧
    ∑ i : Fin P.tests.size, P.weights.getD i 0 = 1 ∧
    (∀ a b, ∑ c, P.G a c * P.info (table P.tests P.model) c b = if a = b then 1 else 0) ∧
    P.domainOk = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, MatQ.dot_eq, MatQ.sum_eq, entryQ_infoTable, dotProduct] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, fun i => ?_, h4, h5, h6⟩
  rw [Array.getD_eq_getD_getElem?]
  cases hi : P.weights[i.val]? with
  | none => simp
  | some w =>
    simp only [Array.all_eq_true, decide_eq_true_eq] at h3
    obtain ⟨hl, rfl⟩ := Array.getElem?_eq_some_iff.1 hi
    simpa using h3 i hl

theorem GR_mul_M (h : P.check = true) : P.GR * P.M = 1 := by
  obtain ⟨-, -, -, -, h5, -⟩ := parts h
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have := congrArg (Rat.cast (K := ℝ)) (h5 a b)
  simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
    Rat.cast_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun c _ => congrArg₂ _ rfl ?_
  simp only [M, infoR, info, MatQ.sum_eq, f]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entryQ_table _ _ i.isLt c.isLt, entryQ_table _ _ i.isLt b.isLt, val_eq_mono, val_eq_mono]
  rfl

/-- `f(x)ᵀ M⁻¹ f(x)` at a point with exact levels is what the checker computes. -/
theorem spread_eq (l : List ℚ) :
    ((P.spread l : ℚ) : ℝ) = quadForm P.GR fun a => P.f a (point l) := by
  rw [spread, MatQ.quad_eq, ← quadForm_map_ratCast]
  congr 1
  funext a
  have h1 := val_eq_mono (P.model.getD a []) l
  rw [f, show point l = fun i => (l.getD i 0 : ℝ) from rfl, ← h1]
  simp [Array.getD_eq_getD_getElem?]

theorem ev_gap (x : ℕ → ℝ) :
    MvPoly.ev P.gap x = P.model.size - P.eff * quadForm P.GR fun a => P.f a x := by
  have h0 : MvPoly.mono (List.replicate P.k 0) x = 1 := mono_zeros _ _ (by simp)
  have h1 : MvPoly.ev (MvPoly.gramQ (fun a : Fin P.model.size => P.model.getD a []) P.G) x = _ :=
    MvPoly.ev_gram (fun a : Fin P.model.size => P.model.getD a []) P.G x
  rw [gap, ev_collect, MvPoly.ev_cons, MvPoly.ev_smul, h1, h0]
  have : (Matrix.map (P.G) (Rat.cast : ℚ → ℝ)) = P.GR := rfl
  rw [this]
  push_cast
  simp only [f]
  ring

/-- **The fitted value is never much more uncertain than at best**: `f(x)ᵀ M⁻¹ f(x) ≤ p / e` at
every point `x` of the domain. -/
theorem spread_le (h : P.check = true) {x : ℕ → ℝ} (hx : x ∈ P.set) :
    quadForm P.GR (fun a => P.f a x) ≤ P.model.size / P.eff := by
  obtain ⟨-, h2, -, -, -, h6⟩ := parts h
  have he : (0 : ℝ) < P.eff := by exact_mod_cast h2
  rw [le_div_iff₀ he, mul_comm]
  unfold domainOk at h6
  unfold set at hx
  split at h6 <;> rename_i heq <;> rw [heq] at hx
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h6
    obtain ⟨y, hy, rfl⟩ := hx
    have := h6.1 y hy
    rw [← spread_eq]
    exact_mod_cast this
  · rename_i B c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
    obtain ⟨⟨⟨hk, -⟩, hc⟩, -⟩ := h6
    have hb := inBox_sqBox (S := evenVars P.k P.gap) (by simp [evenVars, hk]) hx
    have h0 := Cells.sound _ c _ hc _ hb
    have h1 : MvPoly.ev (P.gap.map fun t => (t.1, halve (evenVars P.k P.gap) t.2))
        (sqVar (evenVars P.k P.gap) x) = MvPoly.ev P.gap x := by
      rw [MvPoly.ev, List.map_map, MvPoly.ev]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      simp only [Function.comp]
      rw [mono_halve]
      intro j hj
      simp only [evenVars, List.getD_eq_getElem?_getD, List.getElem?_map] at hj
      by_cases hjk : j < P.k
      · simp only [List.getElem?_range hjk, Option.map_some, Option.getD_some, List.all_eq_true,
          beq_iff_eq] at hj
        simpa using hj t ht
      · simp [List.getElem?_eq_none (l := List.range P.k) (by simpa using hjk)] at hj
    rw [h1, ev_gap] at h0
    linarith

/-- **The tests of the plan are in the domain.** -/
theorem point_mem (h : P.check = true) (i : Fin P.tests.size) :
    point (P.tests.getD i []) ∈ P.set := by
  obtain ⟨-, -, -, -, -, h6⟩ := parts h
  have he : P.tests.getD i [] = P.tests[i] := by simp [Array.getD_eq_getD_getElem?]
  unfold domainOk at h6
  unfold set
  split at h6 <;> rename_i heq <;> rw [heq]
  · simp only [Bool.and_eq_true, Array.all_eq_true] at h6
    exact ⟨_, by simpa [he] using h6.2 i i.isLt, rfl⟩
  · rename_i B c
    simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true, List.all_eq_true,
      List.mem_range] at h6
    intro j hj
    have := h6.2 i i.isLt j (h6.1.1.1 ▸ hj)
    rw [he, point]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

variable {ι : Type} [Fintype ι] {T : ι → ℕ → ℝ} {w : ι → ℝ}

/-- **The D-efficiency is at least `e`**: whatever the points `T i` of the domain and the shares
`w i ≥ 0` with sum 1, the determinant of the information matrix of that plan, times `e^p`, is at
most that of the checked plan. -/
theorem det_le (h : P.check = true) (hT : ∀ i, T i ∈ P.set) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) :
    (infoR T w P.f).det * (P.eff : ℝ) ^ P.model.size ≤ P.M.det := by
  obtain ⟨hp, he, hw0, -⟩ := parts h
  have he : (0 : ℝ) < P.eff := by exact_mod_cast he
  have hp' : (0 : ℝ) < P.model.size := by exact_mod_cast hp
  have : Nonempty (Fin P.model.size) := ⟨⟨0, hp⟩⟩
  have ht : (P.GR * infoR T w P.f).trace ≤ P.model.size / P.eff := by
    rw [trace_mul_infoR]
    calc _ ≤ ∑ i, w i * (P.model.size / P.eff : ℝ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (spread_le h (hT i)) (hw i)
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  have hM : P.M.PosSemidef := posSemidef_infoR (fun i => by exact_mod_cast hw0 i) P.f
  have := det_le_of_trace_le hM (GR_mul_M h) (posSemidef_infoR hw P.f) (by positivity) ht
  rw [Fintype.card_fin, div_div, mul_comm (P.eff : ℝ), ← div_div, div_self hp'.ne', one_div,
    inv_pow] at this
  rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at this

omit [Fintype ι] in
/-- **No plan has a smaller greatest value than `p`** (the other half of the claim, for the
G-efficiency): in every plan on the domain whose information matrix has an inverse `G'`, some of its
own points has `f(x)ᵀ G' f(x) ≥ p`. For the checked plan it is at most `p / e` everywhere
(`spread_le`). -/
theorem exists_spread_ge [Fintype ι] (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) {G' : Matrix (Fin P.model.size) (Fin P.model.size) ℝ}
    (hG : G' * infoR T w P.f = 1) :
    ∃ i, (P.model.size : ℝ) ≤ quadForm G' fun a => P.f a (T i) := by
  by_contra hc
  push Not at hc
  have h2 := trace_mul_infoR G' T w P.f
  rw [hG, Matrix.trace_one, Fintype.card_fin] at h2
  have h3 : ∑ i, w i * quadForm G' (fun a => P.f a (T i)) < ∑ i, w i * (P.model.size : ℝ) := by
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < w j := by
      by_contra hn
      push Not at hn
      have := Finset.sum_nonpos hn
      rw [h1] at this
      linarith
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i).le (hw i))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hc j) hj⟩
  rw [← h2, ← Finset.sum_mul, h1, one_mul] at h3
  exact lt_irrefl _ h3

end Problem

end Optimal

end Englib
