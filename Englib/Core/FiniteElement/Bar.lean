/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Error bounds for finite elements on a bar (Prager–Synge)

The model: `−a u'' + c u = f(x)` on `0 ≤ x ≤ L`, with `u` given at both ends. It describes a bar or
a cable under a distributed load (`c = 0`), heat in a rod with a source, or a cooling fin
(`c > 0`). Here `a > 0` and `c ≥ 0` are constants and `f` is a polynomial.

A finite element program gives values `U₀, …, U_N` at nodes `0 = x₀ < x₁ < … < x_N = L`, joined by
straight lines (`u_h`). This module bounds the error `u − u_h` of **every** exact solution `u`,
using only `u_h`:

1. The checker builds a flux `σ` that balances the load exactly: `σ' = c u_h − f` on each element,
   with `σ` continuous (one free constant `σ₀`).
2. The mismatch `η² = Σ ∫ (σ − a u_h')² / a` bounds the energy of the error:
   `∫ (a e'² + c e²) ≤ η²` (Prager and Synge, 1947).
3. Walking along the bar from the nearer end gives a bound at every point:
   `|u(x) − u_h(x)| ≤ tol` whenever `L η² / (2 a) ≤ tol²`.

All numbers are computed with exact fractions; the integrals of polynomials are exact
(`Englib.Core.Poly`).

## Main definitions

* `Hypercircle.Bar`: the model and the finite element values; `Bar.ok`: the data are sound.
* `Bar.sig`: the balanced flux; `Bar.eta2`: the bound `η²`.
* `Bar.Sol`: `u` is an exact solution (twice differentiable, the equation, the end values).

## Main statements

* `Bar.energy_le`: **the energy of the error is at most `η²`**.
* `Bar.abs_err_le`: **at every point of every element, `|u − u_h| ≤ tol` when
  `L η² / (2a) ≤ tol²`**.

## Implementation notes

The exact solution is assumed differentiable twice at every point of `[0, L]` (two-sided
derivatives, as for a solution on a slightly longer bar), with `u''` continuous there. Only bars
are covered here; `Englib.Core.FiniteElement.Plate` covers rectangular plates. Triangles, solids and
weak solutions are not formalised.
-/

@[expose] public section

open Set intervalIntegral MeasureTheory

namespace Englib

namespace Hypercircle

open Poly

/-- The model `−a u'' + c u = f` and the finite element values `U` at the nodes `x₀ … x_N`, with
the free constant `s0` of the balanced flux. -/
structure Bar where
  /-- Coefficient of `−u''` (stiffness `E A`, or conductance `k A`). -/
  a : ℚ
  /-- Coefficient of `u` (an elastic support, or heat loss to the surroundings). -/
  c : ℚ
  /-- The load, as a polynomial in `x`. -/
  f : List ℚ
  /-- Number of elements. -/
  N : ℕ
  /-- Node positions. -/
  x : ℕ → ℚ
  /-- Finite element values at the nodes. -/
  U : ℕ → ℚ
  /-- Value of the balanced flux at `x₀`. -/
  s0 : ℚ

namespace Bar

variable (B : Bar)

/-- Slope of `u_h` on element `i`. -/
def slope (i : ℕ) : ℚ := (B.U (i + 1) - B.U i) / (B.x (i + 1) - B.x i)

/-- `u_h` on element `i`, as a polynomial. -/
def lin (i : ℕ) : List ℚ := [B.U i - B.slope i * B.x i, B.slope i]

/-- The required change of the flux on element `i`: `c u_h − f`. -/
def rhs (i : ℕ) : List ℚ := add (smul B.c (B.lin i)) (smul (-1) B.f)

/-- The balanced flux on element `i`: `σ' = c u_h − f`, and `σ` continuous from one element to
the next, starting from `s0` at `x₀`. -/
def sig : ℕ → List ℚ
  | 0 => add [B.s0 - evQ (anti (B.rhs 0)) (B.x 0)] (anti (B.rhs 0))
  | i + 1 => add [evQ (sig i) (B.x (i + 1)) - evQ (anti (B.rhs (i + 1))) (B.x (i + 1))]
      (anti (B.rhs (i + 1)))

/-- The mismatch `σ − a u_h'` on element `i`. -/
def res (i : ℕ) : List ℚ := add (B.sig i) [-(B.a * B.slope i)]

/-- The bound `η² = Σᵢ ∫ (σ − a u_h')² / a`. -/
def eta2 : ℚ :=
  ∑ i ∈ Finset.range B.N, integralQ (mul (B.res i) (B.res i)) (B.x i) (B.x (i + 1)) / B.a

/-- The data are sound: at least one element, `x₀ = 0`, increasing nodes, `a > 0`, `c ≥ 0`. -/
def ok : Bool :=
  decide (0 < B.N) && decide (B.x 0 = 0) && decide (0 < B.a) && decide (0 ≤ B.c) &&
    (List.range B.N).all fun i => decide (B.x i < B.x (i + 1))

/-- The length of the bar. -/
def L : ℚ := B.x B.N

/-- What `ok` says. -/
structure Facts : Prop where
  pos : 0 < B.N
  x0 : B.x 0 = 0
  a_pos : 0 < B.a
  c_nonneg : 0 ≤ B.c
  incr : ∀ i < B.N, B.x i < B.x (i + 1)

variable {B}

lemma facts (h : B.ok = true) : B.Facts := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma x_mono (hf : B.Facts) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B.N) : B.x i ≤ B.x j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hf.incr j (by omega)).le
    · rw [le_antisymm hij h]

/-- An exact solution: `u' = u1`, `u1' = u2` on `[0, L]` with `u2` continuous, the equation, and
the end values of the finite element solution. -/
structure Sol (u u1 u2 : ℝ → ℝ) : Prop where
  d1 : ∀ y ∈ Icc (0 : ℝ) B.L, HasDerivAt u (u1 y) y
  d2 : ∀ y ∈ Icc (0 : ℝ) B.L, HasDerivAt u1 (u2 y) y
  c2 : ContinuousOn u2 (Icc (0 : ℝ) B.L)
  ode : ∀ y ∈ Icc (0 : ℝ) B.L, -(B.a : ℝ) * u2 y + B.c * u y = ev B.f y
  left : u 0 = B.U 0
  right : u B.L = B.U B.N

/-! ### Values on an element -/

lemma ev_lin (i : ℕ) (y : ℝ) : ev (B.lin i) y = B.U i + B.slope i * (y - B.x i) := by
  simp only [lin, ev]; push_cast; ring

lemma hasDerivAt_lin (i : ℕ) (y : ℝ) : HasDerivAt (ev (B.lin i)) (B.slope i : ℝ) y := by
  have e : ev (B.lin i) = fun z => (B.U i : ℝ) + B.slope i * (z - B.x i) := by
    funext z; exact ev_lin i z
  rw [e]
  simpa using ((hasDerivAt_id y).sub_const (B.x i : ℝ)).const_mul (B.slope i : ℝ) |>.const_add
    (B.U i : ℝ)

lemma lin_left (i : ℕ) : ev (B.lin i) (B.x i) = B.U i := by rw [ev_lin]; ring

lemma lin_right (i : ℕ) (h : B.x i < B.x (i + 1)) : ev (B.lin i) (B.x (i + 1)) = B.U (i + 1) := by
  rw [ev_lin, slope]
  have : ((B.x (i + 1) : ℚ) : ℝ) - B.x i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.ne')
  push_cast
  field_simp
  ring

lemma ev_rhs (i : ℕ) (y : ℝ) : ev (B.rhs i) y = B.c * ev (B.lin i) y - ev B.f y := by
  simp only [rhs, ev_add, ev_smul]; push_cast; ring

lemma ev_const (k : ℚ) (y : ℝ) : ev [k] y = k := by simp [ev]

lemma hasDerivAt_sig (i : ℕ) (y : ℝ) : HasDerivAt (ev (B.sig i)) (ev (B.rhs i) y) y := by
  cases i with
  | zero =>
    have e : ev (B.sig 0) = fun z => ((B.s0 - evQ (anti (B.rhs 0)) (B.x 0) : ℚ) : ℝ) +
        ev (anti (B.rhs 0)) z := by funext z; simp only [sig, ev_add, ev_const]
    rw [e]; exact (hasDerivAt_anti _ y).const_add _
  | succ i =>
    have e : ev (B.sig (i + 1)) = fun z =>
        ((evQ (B.sig i) (B.x (i + 1)) - evQ (anti (B.rhs (i + 1))) (B.x (i + 1)) : ℚ) : ℝ) +
          ev (anti (B.rhs (i + 1))) z := by funext z; simp only [sig, ev_add, ev_const]
    rw [e]; exact (hasDerivAt_anti _ y).const_add _

/-- **The balanced flux is continuous from one element to the next.** -/
lemma sig_cont (i : ℕ) : ev (B.sig (i + 1)) (B.x (i + 1)) = ev (B.sig i) (B.x (i + 1)) := by
  simp only [sig, ev_add, ev_const]
  push_cast
  rw [cast_evQ, cast_evQ]
  ring

lemma ev_res (i : ℕ) (y : ℝ) : ev (B.res i) y = ev (B.sig i) y - B.a * B.slope i := by
  simp only [res, ev_add, ev_const]; push_cast; ring

/-! ### One element -/

variable {u u1 u2 : ℝ → ℝ}

/-- The error on element `i`. -/
noncomputable def err (u : ℝ → ℝ) (i : ℕ) (y : ℝ) : ℝ := u y - ev (B.lin i) y

/-- Its derivative. -/
noncomputable def derr (u1 : ℝ → ℝ) (i : ℕ) (y : ℝ) : ℝ := u1 y - B.slope i

/-- The product whose change over an element closes the energy balance. -/
noncomputable def W (u u1 : ℝ → ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  ((B.a : ℝ) * u1 y - ev (B.sig i) y) * B.err u i y

lemma elem_sub (hf : B.Facts) {i : ℕ} (hi : i < B.N) :
    Icc (B.x i : ℝ) (B.x (i + 1)) ⊆ Icc 0 (B.L : ℝ) := by
  intro y ⟨h1, h2⟩
  have a : (0 : ℝ) ≤ B.x i := by
    have := x_mono hf (Nat.zero_le i) hi.le; rw [hf.x0] at this; exact_mod_cast this
  have b : (B.x (i + 1) : ℝ) ≤ B.L := by
    simp only [L]; exact_mod_cast x_mono hf (Nat.le_refl _) hi |>.trans (le_refl _) |>.trans
      (x_mono hf (by omega) le_rfl)
  exact ⟨a.trans h1, h2.trans b⟩

lemma hasDerivAt_err (hs : B.Sol u u1 u2) {i : ℕ} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) B.L) :
    HasDerivAt (B.err u i) (B.derr u1 i y) y :=
  (hs.d1 y hy).sub (hasDerivAt_lin i y)

lemma continuousOn_u1 (hs : B.Sol u u1 u2) : ContinuousOn u1 (Icc (0 : ℝ) B.L) :=
  fun y hy => (hs.d2 y hy).continuousAt.continuousWithinAt

lemma continuousOn_u (hs : B.Sol u u1 u2) : ContinuousOn u (Icc (0 : ℝ) B.L) :=
  fun y hy => (hs.d1 y hy).continuousAt.continuousWithinAt

/-- The integrand `a e'² + c e² − (σ − a u_h') e'`. -/
noncomputable def g (u u1 : ℝ → ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  B.a * B.derr u1 i y ^ 2 + B.c * B.err u i y ^ 2 - ev (B.res i) y * B.derr u1 i y

/-- **The change of `W` is the integrand `g`.** -/
lemma hasDerivAt_W (hs : B.Sol u u1 u2) {i : ℕ} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) B.L) :
    HasDerivAt (B.W u u1 i) (B.g u u1 i y) y := by
  have h1 := ((hs.d2 y hy).const_mul (B.a : ℝ)).sub (hasDerivAt_sig (B := B) i y)
  have h := h1.mul (hasDerivAt_err hs (i := i) hy)
  change HasDerivAt (fun z => ((B.a : ℝ) * u1 z - ev (B.sig i) z) * B.err u i z) _ y
  convert h using 1
  have ode := hs.ode y hy
  unfold Bar.g Bar.err Bar.derr
  rw [ev_res, ev_rhs]
  simp only [Pi.sub_apply]
  have : (B.a : ℝ) * u2 y = B.c * u y - ev B.f y := by linarith
  rw [this]
  ring

lemma continuousOn_g (hs : B.Sol u u1 u2) (hf : B.Facts) {i : ℕ} (hi : i < B.N) :
    ContinuousOn (B.g u u1 i) (Icc (B.x i : ℝ) (B.x (i + 1))) := by
  have hu := (continuousOn_u hs).mono (elem_sub hf hi)
  have hu1 := (continuousOn_u1 hs).mono (elem_sub hf hi)
  have hl := (continuous_ev (B.lin i)).continuousOn (s := Icc (B.x i : ℝ) (B.x (i + 1)))
  have hr := (continuous_ev (B.res i)).continuousOn (s := Icc (B.x i : ℝ) (B.x (i + 1)))
  unfold Bar.g Bar.err Bar.derr
  fun_prop

lemma le_x (hf : B.Facts) {i : ℕ} (hi : i < B.N) : (B.x i : ℝ) ≤ B.x (i + 1) := by
  exact_mod_cast (hf.incr i hi).le

/-- **On one element, `∫ g = W(right end) − W(left end)`.** -/
lemma integral_g (hs : B.Sol u u1 u2) (hf : B.Facts) {i : ℕ} (hi : i < B.N) :
    ∫ y in (B.x i : ℝ)..B.x (i + 1), B.g u u1 i y =
      B.W u u1 i (B.x (i + 1)) - B.W u u1 i (B.x i) := by
  refine integral_eq_sub_of_hasDerivAt (fun y hy => ?_) ?_
  · rw [uIcc_of_le (le_x hf hi)] at hy
    exact hasDerivAt_W hs (elem_sub hf hi hy)
  · exact (continuousOn_g hs hf hi).intervalIntegrable_of_Icc (le_x hf hi)

/-- The energy of the error on element `i`. -/
noncomputable def energy (u u1 : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ y in (B.x i : ℝ)..B.x (i + 1), (B.a * B.derr u1 i y ^ 2 + B.c * B.err u i y ^ 2)

lemma elem_bound (hs : B.Sol u u1 u2) (hf : B.Facts) {i : ℕ} (hi : i < B.N) :
    B.energy u u1 i / 2 -
        (∫ y in (B.x i : ℝ)..B.x (i + 1), ev (mul (B.res i) (B.res i)) y) / (2 * B.a) ≤
      B.W u u1 i (B.x (i + 1)) - B.W u u1 i (B.x i) := by
  have ha : (0 : ℝ) < B.a := by exact_mod_cast hf.a_pos
  have hc : (0 : ℝ) ≤ B.c := by exact_mod_cast hf.c_nonneg
  have hle := le_x hf hi
  have hu := (continuousOn_u hs).mono (elem_sub hf hi)
  have hu1 := (continuousOn_u1 hs).mono (elem_sub hf hi)
  have hl := (continuous_ev (B.lin i)).continuousOn (s := Icc (B.x i : ℝ) (B.x (i + 1)))
  have hrr := (continuous_ev (mul (B.res i) (B.res i))).continuousOn
    (s := Icc (B.x i : ℝ) (B.x (i + 1)))
  have iE : IntervalIntegrable (fun y => (B.a : ℝ) * B.derr u1 i y ^ 2 + B.c * B.err u i y ^ 2)
      volume (B.x i : ℝ) (B.x (i + 1)) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    simp only [err, derr]; fun_prop
  have iR := hrr.intervalIntegrable_of_Icc (μ := volume) hle
  have hgi := (continuousOn_g hs hf hi).intervalIntegrable_of_Icc (μ := volume) hle
  have hint := intervalIntegral.integral_mono_on hle
    ((iE.mul_const (1 / 2 : ℝ)).sub (iR.mul_const (1 / (2 * B.a) : ℝ))) hgi fun y _ => by
      unfold Bar.g
      rw [ev_mul]
      set d := B.derr u1 i y
      set e := B.err u i y
      set r := ev (B.res i) y
      have key : 0 ≤ (B.a * d - r) ^ 2 / (2 * B.a) + B.c * e ^ 2 / 2 := by positivity
      have eq : B.a * d ^ 2 + B.c * e ^ 2 - r * d -
          ((B.a * d ^ 2 + B.c * e ^ 2) * (1 / 2) - r * r * (1 / (2 * B.a))) =
          (B.a * d - r) ^ 2 / (2 * B.a) + B.c * e ^ 2 / 2 := by
        field_simp; ring
      linarith
  rw [intervalIntegral.integral_sub (iE.mul_const _) (iR.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_g hs hf hi] at hint
  have e : B.energy u u1 i / 2 -
      (∫ y in (B.x i : ℝ)..B.x (i + 1), ev (mul (B.res i) (B.res i)) y) / (2 * B.a) =
      (∫ y in (B.x i : ℝ)..B.x (i + 1), (B.a * B.derr u1 i y ^ 2 + B.c * B.err u i y ^ 2)) *
        (1 / 2) - (∫ y in (B.x i : ℝ)..B.x (i + 1), ev (mul (B.res i) (B.res i)) y) *
        (1 / (2 * B.a)) := by
    rw [energy]; ring
  rw [e]
  exact hint

/-- `W` is continuous at the nodes: the error and the flux are. -/
lemma W_cont (hf : B.Facts) {i : ℕ} (hi : i < B.N) :
    B.W u u1 i (B.x (i + 1)) = B.W u u1 (i + 1) (B.x (i + 1)) := by
  simp only [W, err, sig_cont, lin_right i (hf.incr i hi), lin_left]

/-- **The energy of the error is at most `η²`.** -/
theorem energy_le (hs : B.Sol u u1 u2) (hf : B.Facts) :
    ∑ i ∈ Finset.range B.N, B.energy u u1 i ≤ B.eta2 := by
  have ha : (0 : ℝ) < B.a := by exact_mod_cast hf.a_pos
  -- The changes of `W` add up to 0: the error is 0 at both ends.
  have tele : ∑ i ∈ Finset.range B.N, (B.W u u1 i (B.x (i + 1)) - B.W u u1 i (B.x i)) = 0 := by
    have e : ∀ i ∈ Finset.range B.N, B.W u u1 i (B.x (i + 1)) - B.W u u1 i (B.x i) =
        B.W u u1 (i + 1) (B.x (i + 1)) - B.W u u1 i (B.x i) := fun i hi => by
      rw [W_cont hf (Finset.mem_range.1 hi)]
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun k => B.W u u1 k (B.x k))]
    have h0 : B.W u u1 0 (B.x 0) = 0 := by
      simp only [W, err, lin_left]
      rw [hf.x0]; push_cast; rw [hs.left]; ring
    have hN : B.W u u1 B.N (B.x B.N) = 0 := by
      simp only [W, err, lin_left]
      have := hs.right; simp only [L] at this; rw [this]; ring
    rw [h0, hN, sub_zero]
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range B.N) =>
    elem_bound hs hf (Finset.mem_range.1 hi)
  rw [tele, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum
  have : (B.eta2 : ℝ) = ∑ i ∈ Finset.range B.N,
      (∫ y in (B.x i : ℝ)..B.x (i + 1), ev (mul (B.res i) (B.res i)) y) / B.a := by
    simp only [eta2]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [cast_integralQ]
  rw [this, ← Finset.sum_div]
  rw [div_sub_div _ _ (two_ne_zero) (by positivity), div_nonpos_iff] at hsum
  rcases hsum with ⟨-, h⟩ | ⟨h, -⟩
  · have := h; nlinarith [this]
  · rw [le_div_iff₀ ha]
    nlinarith

/-! ### At every point -/

/-- The energy bounds `a ∫ e'²` on each element. -/
lemma a_derr_le (hs : B.Sol u u1 u2) (hf : B.Facts) {i : ℕ} (hi : i < B.N) :
    (B.a : ℝ) * ∫ y in (B.x i : ℝ)..B.x (i + 1), B.derr u1 i y ^ 2 ≤ B.energy u u1 i := by
  have hle := le_x hf hi
  have hu := (continuousOn_u hs).mono (elem_sub hf hi)
  have hu1 := (continuousOn_u1 hs).mono (elem_sub hf hi)
  have hl := (continuous_ev (B.lin i)).continuousOn (s := Icc (B.x i : ℝ) (B.x (i + 1)))
  have hc : (0 : ℝ) ≤ B.c := by exact_mod_cast hf.c_nonneg
  rw [← intervalIntegral.integral_const_mul, energy]
  refine integral_mono_on hle ?_ ?_ fun y _ => by nlinarith [sq_nonneg (B.err u i y)]
  · refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    simp only [derr]; fun_prop
  · refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    simp only [err, derr]; fun_prop

/-- On part `[p, q]` of element `i`, the error changes by at most `τ/2 ∫ e'² + (q − p)/(2τ)`. -/
lemma change_le (hs : B.Sol u u1 u2) (hf : B.Facts) {i : ℕ} (hi : i < B.N) {p q : ℝ}
    (hp : (B.x i : ℝ) ≤ p) (hpq : p ≤ q) (hq : q ≤ B.x (i + 1)) {τ : ℝ} (hτ : 0 < τ) :
    |B.err u i q - B.err u i p| ≤
      τ / 2 * (∫ y in (B.x i : ℝ)..B.x (i + 1), B.derr u1 i y ^ 2) + (q - p) / (2 * τ) := by
  have hsub : Icc p q ⊆ Icc (0 : ℝ) B.L := fun y hy =>
    elem_sub hf hi ⟨hp.trans hy.1, hy.2.trans hq⟩
  have hu1 := (continuousOn_u1 hs).mono hsub
  have id : ContinuousOn (fun y => B.derr u1 i y) (Icc p q) := by simp only [derr]; fun_prop
  have id2 : ContinuousOn (fun y => B.derr u1 i y ^ 2) (Icc p q) := id.pow 2
  have hftc : B.err u i q - B.err u i p = ∫ y in p..q, B.derr u1 i y := by
    refine (integral_eq_sub_of_hasDerivAt (fun y hy => ?_)
      (id.intervalIntegrable_of_Icc hpq)).symm
    rw [uIcc_of_le hpq] at hy
    exact hasDerivAt_err hs (hsub hy)
  -- The part is at most the whole element.
  have hpart : (∫ y in p..q, B.derr u1 i y ^ 2) ≤
      ∫ y in (B.x i : ℝ)..B.x (i + 1), B.derr u1 i y ^ 2 := by
    have hu1' := (continuousOn_u1 hs).mono (elem_sub hf hi)
    have whole : ContinuousOn (fun y => B.derr u1 i y ^ 2) (Icc (B.x i : ℝ) (B.x (i + 1))) := by
      simp only [derr]; fun_prop
    exact integral_mono_interval hp hpq hq
      (Filter.Eventually.of_forall fun y => sq_nonneg _)
      (whole.intervalIntegrable_of_Icc (le_x hf hi))
  have bound : ∀ s : ℝ, s = 1 ∨ s = -1 → s * ∫ y in p..q, B.derr u1 i y ≤
      τ / 2 * (∫ y in p..q, B.derr u1 i y ^ 2) + (q - p) / (2 * τ) := by
    intro s hs1
    have hs2 : s ^ 2 = 1 := by rcases hs1 with h | h <;> simp [h]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have : (q - p) / (2 * τ) = ∫ _ in p..q, 1 / (2 * τ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [this, ← integral_add ((id2.intervalIntegrable_of_Icc hpq).const_mul _)
      intervalIntegrable_const]
    refine integral_mono_on hpq ((id.intervalIntegrable_of_Icc hpq).const_mul _)
      (((id2.intervalIntegrable_of_Icc hpq).const_mul _).add intervalIntegrable_const)
      fun y _ => ?_
    set d := B.derr u1 i y
    have h0 : 0 ≤ (τ * (s * d) - 1) ^ 2 / (2 * τ) := by positivity
    have eq : τ / 2 * d ^ 2 + 1 / (2 * τ) - s * d = (τ * (s * d) - 1) ^ 2 / (2 * τ) := by
      rw [show d ^ 2 = s ^ 2 * d ^ 2 by rw [hs2, one_mul]]
      field_simp; ring
    linarith
  rw [hftc, abs_le]
  have hτ2 : 0 ≤ τ / 2 := by positivity
  have b1 := bound 1 (Or.inl rfl)
  have b2 := bound (-1) (Or.inr rfl)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hpart hτ2]

/-- The square of `e'` integrated over element `i`. -/
noncomputable def D (u1 : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ y in (B.x i : ℝ)..B.x (i + 1), B.derr u1 i y ^ 2

lemma D_nonneg (hf : B.Facts) (i : ℕ) (hi : i < B.N) : 0 ≤ B.D u1 i :=
  integral_nonneg (le_x hf hi) fun _ _ => sq_nonneg _

/-- The error at node `k`. -/
noncomputable def V (u : ℝ → ℝ) (k : ℕ) : ℝ := B.err u k (B.x k)

/-- From node `k` to node `j`, the error changes by at most `τ/2 Σ D + (x_j − x_k)/(2τ)`. -/
lemma chain (hs : B.Sol u u1 u2) (hf : B.Facts) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∀ j, k ≤ j → j ≤ B.N → |B.V u j - B.V u k| ≤
      τ / 2 * ∑ i ∈ Finset.Ico k j, B.D u1 i + (B.x j - B.x k) / (2 * τ) := by
  intro j
  induction j with
  | zero => intro h _; rw [Nat.le_zero.1 h]; simp
  | succ j ih =>
    intro hkj hj
    rcases Nat.lt_or_ge j k with h | h
    · rw [show k = j + 1 by omega]; simp
    · have hjN : j < B.N := by omega
      have step := change_le hs hf hjN le_rfl (le_x hf hjN) le_rfl hτ
      have hV : B.V u (j + 1) = B.err u j (B.x (j + 1)) := by
        simp only [V, err, lin_right j (hf.incr j hjN), lin_left]
      have prev := ih h (by omega)
      rw [Finset.sum_Ico_succ_top h]
      have : |B.V u (j + 1) - B.V u k| ≤ |B.err u j (B.x (j + 1)) - B.err u j (B.x j)| +
          |B.V u j - B.V u k| := by
        rw [hV]; simp only [V]
        exact (abs_sub_le _ _ _).trans_eq (by rw [add_comm])
      simp only [D] at prev ⊢
      have e : ((B.x (j + 1) : ℝ) - B.x k) / (2 * τ) =
          ((B.x (j + 1) : ℝ) - B.x j) / (2 * τ) + ((B.x j : ℝ) - B.x k) / (2 * τ) := by ring
      rw [e]
      nlinarith [this, step, prev]

/-- **At every point of every element, the error is at most `tol`**, when `L η² / (2a) ≤ tol²`. -/
theorem abs_err_le (hs : B.Sol u u1 u2) (hf : B.Facts) {tol : ℚ} (htol : 0 < tol)
    (hbound : B.L * B.eta2 / (2 * B.a) ≤ tol ^ 2) {m : ℕ} (hm : m < B.N) {y : ℝ}
    (hy1 : (B.x m : ℝ) ≤ y) (hy2 : y ≤ B.x (m + 1)) : |B.err u m y| ≤ tol := by
  have ha : (0 : ℝ) < B.a := by exact_mod_cast hf.a_pos
  have hL : (0 : ℝ) < B.L := by
    have := x_mono hf (Nat.zero_le 0) (Nat.zero_le B.N)
    have h1 := hf.incr 0 hf.pos
    have h2 := x_mono hf (Nat.succ_le_of_lt hf.pos) le_rfl
    simp only [L]; rw [hf.x0] at h1; exact_mod_cast h1.trans_le h2
  have ht : (0 : ℝ) < tol := by exact_mod_cast htol
  -- `T`: all of `∫ e'²`, at most `η² / a`.
  set T := ∑ i ∈ Finset.range B.N, B.D u1 i with hT
  have hTη : (B.a : ℝ) * T ≤ B.eta2 := by
    rw [hT, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i hi => a_derr_le hs hf (Finset.mem_range.1 hi)).trans
      (energy_le hs hf)
  have hDsub : ∀ s ⊆ Finset.range B.N, ∑ i ∈ s, B.D u1 i ≤ T := fun s hs' =>
    Finset.sum_le_sum_of_subset_of_nonneg hs' fun i hi _ =>
      D_nonneg hf i (Finset.mem_range.1 hi)
  set τ : ℝ := B.L / (2 * tol) with hτdef
  have hτ : 0 < τ := by positivity
  -- From the left end and from the right end.
  have hpart' := change_le hs hf hm le_rfl hy1 hy2 hτ
  have hpart2 := change_le hs hf hm hy1 hy2 le_rfl hτ
  have left := chain hs hf hτ 0 m (Nat.zero_le m) hm.le
  have right := chain hs hf hτ (m + 1) B.N hm (le_refl _)
  have hV0 : B.V u 0 = 0 := by
    simp only [V, err, lin_left]; rw [hf.x0]; push_cast; rw [hs.left]; ring
  have hVN : B.V u B.N = 0 := by
    simp only [V, err, lin_left]; have := hs.right; simp only [L] at this; rw [this]; ring
  have hVm1 : B.V u (m + 1) = B.err u m (B.x (m + 1)) := by
    simp only [V, err, lin_right m (hf.incr m hm), lin_left]
  rw [hV0, sub_zero] at left
  rw [hVN, zero_sub, abs_neg, hVm1] at right
  have sL : ∑ i ∈ Finset.Ico 0 m, B.D u1 i + B.D u1 m ≤ T := by
    rw [← Finset.sum_Ico_succ_top (Nat.zero_le m)]
    exact hDsub _ fun i hi => Finset.mem_range.2 (by simp at hi; omega)
  have sR : B.D u1 m + ∑ i ∈ Finset.Ico (m + 1) B.N, B.D u1 i ≤ T := by
    rw [← Finset.sum_eq_sum_Ico_succ_bot hm]
    exact hDsub _ fun i hi => Finset.mem_range.2 (by simp at hi; omega)
  have x0 : (B.x 0 : ℝ) = 0 := by rw [hf.x0]; simp
  have xL : (B.x B.N : ℝ) = B.L := rfl
  -- `|e(y)| ≤ τ T / 2 + L / (4 τ)`, from the nearer end.
  have hmain : |B.err u m y| ≤ τ / 2 * T + B.L / (4 * τ) := by
    simp only [V] at left
    rw [x0] at left
    simp only [D] at sL sR
    have em : |B.err u m y| ≤ |B.err u m y - B.err u m (B.x m)| + |B.err u m (B.x m)| := by
      have := abs_sub_le (B.err u m y) (B.err u m (B.x m)) 0
      simpa using this
    have em' : |B.err u m y| ≤ |B.err u m (B.x (m + 1)) - B.err u m y| +
        |B.err u m (B.x (m + 1))| := by
      have := abs_sub_le (B.err u m y) (B.err u m (B.x (m + 1))) 0
      simpa [abs_sub_comm] using this
    have hτ2 : 0 ≤ τ / 2 := by positivity
    rcases le_total y (B.L / 2) with hyL | hyL
    · have : |B.err u m y| ≤ τ / 2 * T + y / (2 * τ) := by
        have h1 := mul_le_mul_of_nonneg_left sL hτ2
        simp only [D] at left hpart'
        have e : ((B.x m : ℝ) - 0) / (2 * τ) + (y - B.x m) / (2 * τ) = y / (2 * τ) := by ring
        linarith [em, left, hpart']
      calc |B.err u m y| ≤ τ / 2 * T + y / (2 * τ) := this
        _ ≤ τ / 2 * T + B.L / (4 * τ) := by
          have : y / (2 * τ) ≤ (B.L / 2) / (2 * τ) := div_le_div_of_nonneg_right hyL (by positivity)
          rw [show B.L / (4 * τ) = (B.L / 2) / (2 * τ) by field_simp; ring]
          linarith
    · have : |B.err u m y| ≤ τ / 2 * T + (B.L - y) / (2 * τ) := by
        have h1 := mul_le_mul_of_nonneg_left sR hτ2
        simp only [D] at right hpart2
        rw [xL] at right
        have e : ((B.L : ℝ) - y) / (2 * τ) =
            ((B.x (m + 1) : ℝ) - y) / (2 * τ) + (B.L - B.x (m + 1)) / (2 * τ) := by ring
        nlinarith [em', right, hpart2]
      calc |B.err u m y| ≤ τ / 2 * T + (B.L - y) / (2 * τ) := this
        _ ≤ τ / 2 * T + B.L / (4 * τ) := by
          have : (B.L - y) / (2 * τ) ≤ (B.L / 2) / (2 * τ) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          rw [show B.L / (4 * τ) = (B.L / 2) / (2 * τ) by field_simp; ring]
          linarith
  -- With `τ = L / (2 tol)`: `τ T / 2 ≤ tol / 2` and `L / (4 τ) = tol / 2`.
  have hb : (B.L : ℝ) * B.eta2 / (2 * B.a) ≤ tol ^ 2 := by exact_mod_cast hbound
  have hT2 : (B.L : ℝ) * T ≤ 2 * tol ^ 2 := by
    have : (B.L : ℝ) * (B.a * T) ≤ B.L * B.eta2 := mul_le_mul_of_nonneg_left hTη hL.le
    rw [div_le_iff₀ (by positivity)] at hb
    nlinarith
  have e1 : τ / 2 * T = B.L * T / (4 * tol) := by rw [hτdef]; field_simp; ring
  have e2 : (B.L : ℝ) / (4 * τ) = tol / 2 := by rw [hτdef]; field_simp; ring
  have e3 : (B.L : ℝ) * T / (4 * tol) ≤ tol / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

end Bar

end Hypercircle

end Englib
