/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Rat.Cast.Order

/-!
# Polynomials with fraction coefficients, and their exact integrals

A polynomial is the list of its coefficients, lowest power first: `[c₀, c₁, c₂]` is
`c₀ + c₁ x + c₂ x²`. Checkers compute with them exactly (sums, products, antiderivatives, values at
fractions), and this module proves what the results mean for real numbers: in particular, the
integral of a polynomial from `a` to `b` is the difference of its antiderivative's values.

## Main definitions

* `Poly.ev p x`: the value at a real `x`; `Poly.evQ p q`: the value at a fraction.
* `Poly.add`, `Poly.smul`, `Poly.mul`, `Poly.anti` (the antiderivative that is 0 at 0),
  `Poly.deriv`.

## Main statements

* `Poly.ev_add`, `Poly.ev_smul`, `Poly.ev_mul`, `Poly.cast_evQ`: the operations do what they say.
* `Poly.hasDerivAt_anti`: **the derivative of `anti p` is `p`**; `Poly.hasDerivAt_ev`: the
  derivative of `p` is `deriv p`.
* `Poly.integral_eq`: **`∫ₐᵇ p = anti p (b) − anti p (a)`**.

## Summary

- Listed as: `Core.Poly`, `Core.FiniteElement.Bar`
- Contents: exact integrals of polynomials; error bounds of finite elements on a bar
- Results: **every exact solution is within `tol` of the finite element solution when `L η² / (2a) ≤
  tol²`**
-/

@[expose] public section

namespace Englib

namespace Poly

/-- Value of the polynomial `p` at the real `x` (Horner's rule). -/
noncomputable def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => c + x * ev p x

/-- Value of the polynomial `p` at the fraction `x`. -/
def evQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: p, x => c + x * evQ p x

lemma cast_evQ : ∀ (p : List ℚ) (x : ℚ), ((evQ p x : ℚ) : ℝ) = ev p x
  | [], _ => by simp [evQ, ev]
  | c :: p, x => by simp [evQ, ev, cast_evQ p x]

/-- Sum of two polynomials. -/
def add : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

lemma ev_add : ∀ (p q : List ℚ) (x : ℝ), ev (add p q) x = ev p x + ev q x
  | [], q, x => by simp [add, ev]
  | a :: p, [], x => by simp [add, ev]
  | a :: p, b :: q, x => by simp only [add, ev, ev_add p q x]; push_cast; ring

/-- A number times a polynomial. -/
def smul (k : ℚ) (p : List ℚ) : List ℚ := p.map (k * ·)

lemma ev_smul (k : ℚ) : ∀ (p : List ℚ) (x : ℝ), ev (smul k p) x = k * ev p x
  | [], x => by simp [smul, ev]
  | c :: p, x => by
    have := ev_smul k p x
    simp only [smul, List.map_cons, ev] at this ⊢
    rw [this]; push_cast; ring

/-- Product of two polynomials. -/
def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

lemma ev_mul : ∀ (p q : List ℚ) (x : ℝ), ev (mul p q) x = ev p x * ev q x
  | [], q, x => by simp [mul, ev]
  | a :: p, q, x => by
    simp only [mul, ev_add, ev_smul, ev, ev_mul p q x]; push_cast; ring

/-- The antiderivative of `x^k (c₀ + c₁ x + …)` without its factor `x^(k+1)`: the coefficients
`cⱼ / (k + j + 1)`. -/
def antiAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, c :: p => (c / (k + 1)) :: antiAux (k + 1) p

/-- The antiderivative of `p` that is 0 at 0. -/
def anti (p : List ℚ) : List ℚ := 0 :: antiAux 0 p

lemma hasDerivAt_antiAux : ∀ (p : List ℚ) (k : ℕ) (x : ℝ),
    HasDerivAt (fun y => y ^ (k + 1) * ev (antiAux k p) y) (x ^ k * ev p x) x
  | [], k, x => by simpa [antiAux, ev] using hasDerivAt_const x (0 : ℝ)
  | c :: p, k, x => by
    have h1 := (hasDerivAt_pow (k + 1) x).const_mul ((c / (k + 1) : ℚ) : ℝ)
    have h2 := hasDerivAt_antiAux p (k + 1) x
    have e : (fun y => y ^ (k + 1) * ev (antiAux k (c :: p)) y) =
        fun y => ((c / (k + 1) : ℚ) : ℝ) * y ^ (k + 1) +
          y ^ (k + 1 + 1) * ev (antiAux (k + 1) p) y :=
      by funext y; simp only [antiAux, ev]; ring
    rw [e]
    convert h1.add h2 using 1
    simp only [ev]
    push_cast
    field_simp
    ring

/-- **The derivative of `anti p` is `p`.** -/
theorem hasDerivAt_anti (p : List ℚ) (x : ℝ) : HasDerivAt (ev (anti p)) (ev p x) x := by
  have := hasDerivAt_antiAux p 0 x
  simp only [zero_add, pow_one, pow_zero, one_mul] at this
  have e : ev (anti p) = fun y => y * ev (antiAux 0 p) y := by
    funext y; simp [anti, ev]
  rwa [e]

lemma continuous_ev : ∀ p : List ℚ, Continuous (ev p)
  | [] => by simpa [ev] using continuous_const
  | c :: p => by
    have := continuous_ev p
    simp only [ev]
    fun_prop

/-- The derivative of a polynomial: for `c + x p`, it is `p + x p'`. -/
def deriv : List ℚ → List ℚ
  | [] => []
  | _ :: p => add p (0 :: deriv p)

/-- **The derivative of `ev p` is `ev (deriv p)`.** -/
theorem hasDerivAt_ev : ∀ (p : List ℚ) (x : ℝ), HasDerivAt (ev p) (ev (deriv p) x) x
  | [], x => by simpa [ev, deriv] using hasDerivAt_const x (0 : ℝ)
  | c :: p, x => by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_ev p x)).const_add (c : ℝ)
    have e : ev (c :: p) = fun y => (c : ℝ) + id y * ev p y := by funext y; simp [ev]
    rw [e]
    convert h using 1
    simp [deriv, ev_add, ev]

/-- **The integral of a polynomial from `a` to `b` is the change of its antiderivative.** -/
theorem integral_eq (p : List ℚ) (a b : ℝ) :
    ∫ x in a..b, ev p x = ev (anti p) b - ev (anti p) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_anti p x)
    ((continuous_ev p).intervalIntegrable a b)

/-- The integral of `p` from `a` to `b`, computed with fractions. -/
def integralQ (p : List ℚ) (a b : ℚ) : ℚ := evQ (anti p) b - evQ (anti p) a

lemma cast_integralQ (p : List ℚ) (a b : ℚ) :
    ((integralQ p a b : ℚ) : ℝ) = ∫ x in (a : ℝ)..b, ev p x := by
  rw [integral_eq, integralQ]
  push_cast
  rw [cast_evQ, cast_evQ]

end Poly

end Englib
