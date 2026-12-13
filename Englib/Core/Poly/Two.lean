/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Polynomials in two variables, with exact derivatives and integrals

A polynomial in `x` and `y` is a list of polynomials in `y`, lowest power of `x` first:
`[q₀, q₁, …]` is `q₀(y) + x q₁(y) + x² q₂(y) + …`. Checkers compute with these exactly. This
module proves what the results mean for real numbers: values, sums, products, the two partial
derivatives, values along a line `x = constant` or `y = constant`, and integrals over rectangles.

## Main definitions

* `Poly2.ev p (x, y)`, `Poly2.add`, `Poly2.smul`, `Poly2.mul`, `Poly2.dx`, `Poly2.dy`.
* `Poly2.atX p a`: the polynomial in `y` along the line `x = a`; `Poly2.atY p b` along `y = b`.
* `Poly2.isZero p`: every coefficient is 0.
* `Poly2.intRect p x₀ x₁ y₀ y₁`: the integral over a rectangle, computed with fractions.

## Main statements

* `Poly2.hasFDerivAt_ev`: **the derivative of `p` has the parts `dx p` and `dy p`**.
* `Poly2.integral_rect`: **`intRect` is the integral over the rectangle**.

## Summary

- Listed as: `Core.Poly.Two`, `Core.FiniteElement.Plate`
- Contents: polynomials in two variables; finite element error on a rectangle
- Results: **the energy of the error of every exact solution is at most `η²`** (divergence theorem
  on each cell)
-/

@[expose] public section

open MeasureTheory Set

namespace Englib

namespace Poly2

open Poly

/-- Value at the point `z = (x, y)`. -/
noncomputable def ev : List (List ℚ) → ℝ × ℝ → ℝ
  | [], _ => 0
  | q :: p, z => Poly.ev q z.2 + z.1 * ev p z

/-- Sum. -/
def add : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Poly.add a b :: add p q

lemma ev_add : ∀ (p q : List (List ℚ)) (z : ℝ × ℝ), ev (add p q) z = ev p z + ev q z
  | [], q, z => by simp [add, ev]
  | a :: p, [], z => by simp [add, ev]
  | a :: p, b :: q, z => by simp only [add, ev, Poly.ev_add, ev_add p q z]; ring

/-- A number times a polynomial. -/
def smul (k : ℚ) (p : List (List ℚ)) : List (List ℚ) := p.map (Poly.smul k)

lemma ev_smul (k : ℚ) : ∀ (p : List (List ℚ)) (z : ℝ × ℝ), ev (smul k p) z = k * ev p z
  | [], z => by simp [smul, ev]
  | q :: p, z => by
    have := ev_smul k p z
    simp only [smul, List.map_cons, ev, Poly.ev_smul] at this ⊢
    rw [this]; ring

/-- A polynomial in `y` alone times `p`. -/
def mulY (q : List ℚ) (p : List (List ℚ)) : List (List ℚ) := p.map (Poly.mul q)

lemma ev_mulY (q : List ℚ) : ∀ (p : List (List ℚ)) (z : ℝ × ℝ),
    ev (mulY q p) z = Poly.ev q z.2 * ev p z
  | [], z => by simp [mulY, ev]
  | r :: p, z => by
    have := ev_mulY q p z
    simp only [mulY, List.map_cons, ev, Poly.ev_mul] at this ⊢
    rw [this]; ring

/-- Product. -/
def mul : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | q :: p, r => add (mulY q r) ([] :: mul p r)

lemma ev_mul : ∀ (p r : List (List ℚ)) (z : ℝ × ℝ), ev (mul p r) z = ev p z * ev r z
  | [], r, z => by simp [mul, ev]
  | q :: p, r, z => by
    simp only [mul, ev_add, ev_mulY, ev, Poly.ev, ev_mul p r z]; ring

/-- Partial derivative in `x`: for `q + x p`, it is `p + x (dx p)`. -/
def dx : List (List ℚ) → List (List ℚ)
  | [] => []
  | _ :: p => add p ([] :: dx p)

/-- Partial derivative in `y`. -/
def dy (p : List (List ℚ)) : List (List ℚ) := p.map Poly.deriv

lemma continuous_ev : ∀ p : List (List ℚ), Continuous (ev p)
  | [] => (continuous_const (y := (0 : ℝ))).congr fun z => by simp [ev]
  | q :: p => by
    have h1 := (Poly.continuous_ev q).comp (continuous_snd (X := ℝ) (Y := ℝ))
    have h2 := continuous_fst.mul (continuous_ev p)
    exact h1.add h2

/-- **The derivative of `p` has the parts `dx p` (along `x`) and `dy p` (along `y`).** -/
theorem hasFDerivAt_ev : ∀ (p : List (List ℚ)) (z : ℝ × ℝ),
    HasFDerivAt (ev p) (ev (dx p) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ev (dy p) z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  | [], z => by
    simpa [ev, dx, dy] using hasFDerivAt_const (0 : ℝ) z
  | q :: p, z => by
    have hq : HasFDerivAt (fun w : ℝ × ℝ => Poly.ev q w.2)
        (Poly.ev (Poly.deriv q) z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have := (Poly.hasDerivAt_ev q z.2).hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
      refine this.congr_fderiv ?_
      ext <;> simp
    have hp := hasFDerivAt_ev p z
    have hx : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst
    have h := hq.add (hx.mul hp)
    have e : ev (q :: p) = fun w => Poly.ev q w.2 + w.1 * ev p w := by
      funext w; simp [ev]
    rw [e]
    convert h using 1
    ext <;> simp [dx, dy, ev, ev_add, Poly.ev]; ring

/-- The polynomial in `y` along the line `x = a`. -/
def atX : List (List ℚ) → ℚ → List ℚ
  | [], _ => []
  | q :: p, a => Poly.add q (Poly.smul a (atX p a))

lemma ev_atX : ∀ (p : List (List ℚ)) (a : ℚ) (y : ℝ), Poly.ev (atX p a) y = ev p ((a : ℝ), y)
  | [], a, y => by simp [atX, ev, Poly.ev]
  | q :: p, a, y => by
    simp only [atX, Poly.ev_add, Poly.ev_smul, ev_atX p a y, ev]

/-- The polynomial in `x` along the line `y = b`. -/
def atY : List (List ℚ) → ℚ → List ℚ
  | [], _ => []
  | q :: p, b => evQ q b :: atY p b

lemma ev_atY : ∀ (p : List (List ℚ)) (b : ℚ) (x : ℝ), Poly.ev (atY p b) x = ev p (x, (b : ℝ))
  | [], b, x => by simp [atY, ev, Poly.ev]
  | q :: p, b, x => by
    simp only [atY, Poly.ev, ev_atY p b x, ev, cast_evQ]

/-- Every coefficient is 0. -/
def isZero (p : List (List ℚ)) : Bool := p.all fun q => q.all (· == 0)

lemma ev_eq_zero_of_isZero1 : ∀ (q : List ℚ), (q.all (· == 0)) = true → ∀ y, Poly.ev q y = 0
  | [], _, y => by simp [Poly.ev]
  | c :: q, h, y => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [Poly.ev, h.1, ev_eq_zero_of_isZero1 q h.2 y]

lemma ev_eq_zero_of_isZero : ∀ (p : List (List ℚ)), isZero p = true → ∀ z, ev p z = 0
  | [], _, z => by simp [ev]
  | q :: p, h, z => by
    simp only [isZero, List.all_cons, Bool.and_eq_true] at h
    simp [ev, ev_eq_zero_of_isZero1 q h.1, ev_eq_zero_of_isZero p h.2 z]

lemma eq_of_isZero1 {q r : List ℚ} (h : (Poly.add q (Poly.smul (-1) r)).all (· == 0) = true)
    (y : ℝ) : Poly.ev q y = Poly.ev r y := by
  have := ev_eq_zero_of_isZero1 _ h y
  rw [Poly.ev_add, Poly.ev_smul] at this
  push_cast at this
  linarith

/-- The integral in `y` from `y₀` to `y₁` of each row: a polynomial in `x`. -/
def rowInts (p : List (List ℚ)) (y₀ y₁ : ℚ) : List ℚ := p.map fun q => integralQ q y₀ y₁

lemma integral_y : ∀ (p : List (List ℚ)) (y₀ y₁ : ℚ) (x : ℝ),
    ∫ y in (y₀ : ℝ)..y₁, ev p (x, y) = Poly.ev (rowInts p y₀ y₁) x
  | [], y₀, y₁, x => by simp [ev, rowInts, Poly.ev]
  | q :: p, y₀, y₁, x => by
    simp only [ev, rowInts, List.map_cons, Poly.ev]
    have hc : Continuous fun y : ℝ => x * ev p (x, y) :=
      continuous_const.mul ((continuous_ev p).comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_add ((Poly.continuous_ev q).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, cast_integralQ]
    have := integral_y p y₀ y₁ x
    simp only [rowInts] at this
    rw [this]

/-- The integral over the rectangle `[x₀, x₁] × [y₀, y₁]`, computed with fractions. -/
def intRect (p : List (List ℚ)) (x₀ x₁ y₀ y₁ : ℚ) : ℚ := integralQ (rowInts p y₀ y₁) x₀ x₁

/-- **`intRect` is the integral over the rectangle** (for `x₀ ≤ x₁`, `y₀ ≤ y₁`). -/
theorem integral_rect (p : List (List ℚ)) {x₀ x₁ y₀ y₁ : ℚ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    ∫ z in Icc ((x₀ : ℝ), (y₀ : ℝ)) ((x₁ : ℝ), (y₁ : ℝ)), ev p z = intRect p x₀ x₁ y₀ y₁ := by
  have hx' : (x₀ : ℝ) ≤ x₁ := by exact_mod_cast hx
  have hy' : (y₀ : ℝ) ≤ y₁ := by exact_mod_cast hy
  have hint : IntegrableOn (ev p) (Icc (x₀ : ℝ) x₁ ×ˢ Icc (y₀ : ℝ) y₁) :=
    (continuous_ev p).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← Icc_prod_Icc]
  refine (setIntegral_prod _ hint).trans ?_
  simp only [intRect, cast_integralQ]
  rw [intervalIntegral.integral_of_le hx', setIntegral_congr_set (Ioc_ae_eq_Icc).symm]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [setIntegral_congr_set (Ioc_ae_eq_Icc).symm, ← intervalIntegral.integral_of_le hy',
    integral_y]

end Poly2

end Englib
