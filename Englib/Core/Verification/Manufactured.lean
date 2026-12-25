/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Verification.Manufactured.Defs
public import Englib.Core.Poly.Multi

/-!
# Manufactured solutions of linear differential operators

Code verification by the method of manufactured solutions: choose a solution `u`, apply the
differential operator `L` of the code to it by hand, and give the result `f = L u` to the code as
its source term (with boundary data taken from `u` too). The code then has an exact solution to
be compared with, on any domain and with any coefficients. The weak point is the hand
computation: with a wrong `f`, the code solves another problem, and a correct code looks wrong
(or a wrong one right). See P. J. Roache, "Code verification by the method of manufactured
solutions", *J. Fluids Eng.* 124 (2002) 4-10, doi 10.1115/1.1436090, and the public report of
the same title, Sandia National Laboratories SAND2000-1444 (2000), doi 10.2172/759450.

Here `L = Σ a_k(x) D^{α_k}` is a linear operator whose coefficients `a_k` are polynomials, in
any number of variables (time is one of them), and `u` and `f` are polynomials with fraction
coefficients. `Manufactured.apply L u` is the polynomial `L u`, computed exactly; this module
proves that it is the operator of calculus applied to the function `u`: the formal partial
derivative of a polynomial is the derivative of its values. So when `L u` and `f` have the same
coefficients, `(L u)(x) = f(x)` at every real point.

## Main definitions

* `Manufactured.pdMulti α p`, `Manufactured.apply L u`, `Manufactured.Solves L u f` (in
  `Manufactured.Defs`): the derivative of a multi-index, the polynomial `L u`, and the check.
* `Manufactured.partialDeriv i g`: the partial derivative of a real function `g` of the point
  `x : ℕ → ℝ`, the derivative of `s ↦ g (x with xᵢ = s)` at `s = xᵢ`.
* `Manufactured.multiDeriv α g`, `Manufactured.applyR L g`: the derivative of a multi-index and
  the operator, on real functions.
* `Manufactured.Face`, `Manufactured.Face.Holds`: a boundary condition
  `alpha · u + beta · ∂u/∂n = g` on a face `xᵢ = c` of a box, and its check.

## Main statements

* `Manufactured.hasDerivAt_ev_update`, `Manufactured.partialDeriv_ev`: **the formal partial
  derivative is the derivative of the values**.
* `Manufactured.multiDeriv_ev`: the same for a multi-index.
* `Manufactured.ev_apply`: `ev (apply L u) x = applyR L (ev u) x`.
* `Manufactured.Solves.eq`: **`Solves L u f` gives `(L u)(x) = f(x)` at every real point**.
* `Manufactured.Face.Holds.eq`: **at every point of the face, the boundary condition holds**.

## Implementation notes

`partialDeriv` uses `deriv`, which is `0` where a function has no derivative. For a polynomial
each derivative taken exists (`hasDerivAt_ev_update`), so nothing is hidden: the statements are
about true derivatives. A multi-index is applied variable by variable, `x₀` first; for
polynomials the order does not matter, and it is not proved here because nothing needs it.

The statements are about the polynomials given. That the code was run with this source and
these boundary data, and that its errors are the ones reported, is evidence the checker does not
have. A polynomial solution that the scheme reproduces exactly (a low degree) gives a zero error
and no observed order. Operators that are not linear (a convective term `u ∂u/∂x`) and solutions
that are not polynomials (trigonometric, exponential) are not covered.

A boundary condition is a statement about one face, and the data `g` are compared with the
solution on that face only (`Face.Holds` restricts both sides). Nothing says that the conditions
given cover the boundary, that there is one per face, or that the problem they make with `L` is
well posed: `u` solves it, and that is all.

## Tags

code verification, method of manufactured solutions, differential operator, source term

## Summary

- Contents: the method of manufactured solutions for linear differential operators with
  polynomial coefficients and a polynomial solution, in any number of variables; boundary
  conditions on the faces of a box
- Results: **the formal derivative of a polynomial is the derivative of its values**; hence
  **`L u = f` coefficient by coefficient gives `(L u)(x) = f(x)` at every point**, and the same
  for Dirichlet, Neumann and Robin data on a face
-/

@[expose] public section

open Finset

namespace Englib

namespace Verification

namespace Manufactured

open MvPoly

/-- The partial derivative in `xᵢ` of a real function `g` of the point `x : ℕ → ℝ`: the
derivative of `s ↦ g (x with xᵢ = s)` at `s = xᵢ` (`0` where `g` has none). -/
noncomputable def partialDeriv (i : ℕ) (g : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  deriv (fun s => g (Function.update x i s)) (x i)

/-- **The formal partial derivative is the derivative of the values**: moving `xᵢ` alone, the
value of the polynomial `p` has the derivative `ev (pd i p) x`. -/
theorem hasDerivAt_ev_update (p : MvPoly) (i : ℕ) (x : ℕ → ℝ) :
    HasDerivAt (fun s => ev p (Function.update x i s)) (ev (pd i p) x) (x i) := by
  have hy : ∀ j, HasDerivAt (fun s => Function.update x i s j)
      (if j = i then (1 : ℝ) else 0) (x i) := by
    intro j
    by_cases h : j = i
    · subst h
      simpa using hasDerivAt_id' (x j)
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (x i) (x j)
  have h := hasDerivAt_ev p (N := max (maxLen p) (i + 1)) (le_max_left _ _) hy
  refine h.congr_deriv ?_
  rw [Function.update_eq_self]
  have hi : i < max (maxLen p) (i + 1) := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
  simp [mul_ite, Finset.sum_ite_eq', hi]

/-- The partial derivative of the function of a polynomial is the function of its formal
partial derivative. -/
theorem partialDeriv_ev (i : ℕ) (p : MvPoly) : partialDeriv i (ev p) = ev (pd i p) :=
  funext fun x => (hasDerivAt_ev_update p i x).deriv

/-- The partial derivative in `xᵢ`, taken `k` times, of a real function. -/
noncomputable def iterPartial (i : ℕ) : ℕ → ((ℕ → ℝ) → ℝ) → (ℕ → ℝ) → ℝ
  | 0, g => g
  | k + 1, g => iterPartial i k (partialDeriv i g)

/-- The derivative of a real function with the orders `α`, the first of them for `xᵢ`. -/
noncomputable def multiDerivFrom : ℕ → List ℕ → ((ℕ → ℝ) → ℝ) → (ℕ → ℝ) → ℝ
  | _, [], g => g
  | i, k :: α, g => multiDerivFrom (i + 1) α (iterPartial i k g)

/-- The derivative `D^α g` of a real function: `α₀` times in `x₀`, then `α₁` times in `x₁`, and
so on. -/
noncomputable def multiDeriv (α : List ℕ) (g : (ℕ → ℝ) → ℝ) : (ℕ → ℝ) → ℝ :=
  multiDerivFrom 0 α g

lemma iterPartial_ev (i : ℕ) : ∀ (k : ℕ) (p : MvPoly),
    iterPartial i k (ev p) = ev (pdIter i k p)
  | 0, _ => rfl
  | k + 1, p => by rw [iterPartial, partialDeriv_ev, iterPartial_ev i k, pdIter]

lemma multiDerivFrom_ev : ∀ (α : List ℕ) (i : ℕ) (p : MvPoly),
    multiDerivFrom i α (ev p) = ev (pdMultiFrom i α p)
  | [], _, _ => rfl
  | k :: α, i, p => by
    rw [multiDerivFrom, iterPartial_ev, multiDerivFrom_ev α (i + 1), pdMultiFrom]

/-- **The formal derivative of a multi-index is the derivative of the values.** -/
theorem multiDeriv_ev (α : List ℕ) (p : MvPoly) : multiDeriv α (ev p) = ev (pdMulti α p) :=
  multiDerivFrom_ev α 0 p

/-- The operator `L = Σ a_k(x) D^{α_k}` applied to a real function `g`, at the point `x`. -/
noncomputable def applyR (L : Operator) (g : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  (L.map fun t => ev t.1 x * multiDeriv t.2 g x).sum

/-- **The polynomial `L u` is the operator applied to the function `u`.** -/
theorem ev_apply (L : Operator) (u : MvPoly) (x : ℕ → ℝ) :
    ev (apply L u) x = applyR L (ev u) x := by
  rw [apply, ev_flatMap, applyR]
  simp only [applyTerm, ev_mul, multiDeriv_ev]

/-- **A checked manufactured solution solves its problem at every point**: if `L u` and `f`
have the same coefficients, then `(L u)(x) = f(x)` for every real `x`, with the derivatives of
calculus. -/
theorem Solves.eq {L : Operator} {u f : MvPoly} (h : Solves L u f) (x : ℕ → ℝ) :
    applyR L (ev u) x = ev f x := by
  rw [← ev_apply]
  exact ev_eq_of_eqv h x

/-- A polynomial is zero at every point when `isZero` says so. -/
theorem ev_eq_zero_of_isZero {p : MvPoly} (h : isZero p = true) (x : ℕ → ℝ) : ev p x = 0 := by
  simpa using ev_eq_of_eqv (q := []) h x

lemma mono_var : ∀ (i : ℕ) (x : ℕ → ℝ), mono (List.replicate i 0 ++ [1]) x = x i
  | 0, x => by simp [mono]
  | i + 1, x => by
    simp only [List.replicate_succ, List.cons_append, mono, pow_zero, one_mul]
    exact mono_var i fun j => x (j + 1)

/-- The value of the polynomial `xᵢ` is `x i`. -/
@[simp] theorem ev_var (i : ℕ) (x : ℕ → ℝ) : ev (var i) x = x i := by
  simp [var, ev_cons, mono_var]

/-- The value of a restriction is the value at the point moved to the plane `xᵢ = c`. -/
theorem ev_restrict (i : ℕ) (c : ℚ) (p : MvPoly) (x : ℕ → ℝ) :
    ev (restrict i c p) x = ev p (Function.update x i (c : ℝ)) := by
  rw [restrict, ev_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The value of the left side of a boundary condition:
`alpha · u + beta · normal · ∂u/∂xᵢ`, with the derivative of calculus. -/
theorem Face.ev_lhs (F : Face) (u : MvPoly) (x : ℕ → ℝ) :
    ev (F.lhs u) x =
      F.alpha * ev u x + F.beta * (F.normal * partialDeriv F.i (ev u) x) := by
  rw [Face.lhs, ev_add, ev_smul, ev_smul, partialDeriv_ev]
  push_cast
  ring

/-- **A checked boundary condition holds at every point of its face**: for every real `x` with
`xᵢ = c`, `alpha · u(x) + beta · normal · ∂u/∂xᵢ(x) = g(x)`. -/
theorem Face.Holds.eq {F : Face} {u : MvPoly} (h : F.Holds u) (x : ℕ → ℝ)
    (hx : x F.i = (F.c : ℝ)) :
    F.alpha * ev u x + F.beta * (F.normal * partialDeriv F.i (ev u) x) = ev F.g x := by
  have hup : Function.update x F.i (F.c : ℝ) = x := by
    rw [← hx]
    exact Function.update_eq_self _ _
  have h' := ev_eq_of_eqv h x
  rw [ev_restrict, ev_restrict, hup, Face.ev_lhs] at h'
  exact h'

end Manufactured

end Verification

end Englib
