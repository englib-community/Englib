/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Core.QuadForm

/-!
# Polynomials in any number of variables, with exact identities

A polynomial is a list of terms `(c, e)`: the fraction `c` times the monomial
`x₀^e₀ x₁^e₁ ⋯` given by the list of exponents `e` (variable `0` first; missing exponents are
`0`). Checkers compute with these exactly: sums, products, partial derivatives, and the
**Gram polynomial** `z(x)ᵀ Q z(x)` of a matrix `Q` and a list of monomials `z`. This module
proves what the results mean for real numbers, and that two polynomials with the same
coefficients (`MvPoly.eqv`, a Boolean check) take the same value everywhere.

## Main definitions

* `MvPoly.mono e x`, `MvPoly.ev p x`: values at a real point `x : ℕ → ℝ`.
* `MvPoly.add`, `MvPoly.smul`, `MvPoly.mul`, `MvPoly.pd i p` (the partial derivative in
  variable `i`), `MvPoly.gram z Q`.
* `MvPoly.coeff p e`, `MvPoly.eqv p q`: coefficients after dropping trailing zero
  exponents, and the check that two polynomials have the same coefficients.

## Main statements

* `MvPoly.ev_add`, `MvPoly.ev_smul`, `MvPoly.ev_mul`, `MvPoly.ev_gram`: the operations do what
  they say; `ev_gram`: `ev (gram z Q) x = z(x)ᵀ Q z(x)`.
* `MvPoly.hasDerivAt_ev`: **the chain rule**: along a curve `y(t)`, the derivative of
  `ev p (y t)` is `Σᵢ ev (pd i p) (y t) · yᵢ'(t)`.
* `MvPoly.ev_eq_of_eqv`: **same coefficients, same values**.

## Implementation notes

The check `eqv` compares coefficients term by term (quadratic in the number of terms); it
is sound but not complete when the same monomial is written in two ways that `trim` does
not identify (it identifies every way, since only trailing zeros can differ).

## Summary

- Contents: polynomials in any number of variables (lists of terms)
- Results: sums, products, powers, substitution, partial derivatives, Gram forms `z(x)ᵀQz(x)`; **the
  chain rule** along a curve; **same coefficients, same values** (exact identity check)
-/

@[expose] public section

open Finset

namespace Englib

/-- A polynomial in the variables `x₀, x₁, …`: a list of terms `(coefficient, exponents)`. -/
abbrev MvPoly := List (ℚ × List ℕ)

namespace MvPoly

/-- The value of the monomial with exponents `e` at the point `x`. -/
noncomputable def mono : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 1
  | k :: e, x => x 0 ^ k * mono e (fun i => x (i + 1))

/-- The value of the polynomial `p` at the point `x`. -/
noncomputable def ev (p : MvPoly) (x : ℕ → ℝ) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * mono t.2 x).sum

@[simp] lemma ev_nil (x : ℕ → ℝ) : ev [] x = 0 := rfl

lemma ev_cons (t : ℚ × List ℕ) (p : MvPoly) (x : ℕ → ℝ) :
    ev (t :: p) x = t.1 * mono t.2 x + ev p x := by
  simp [ev]

/-- Exponents of a product: the sum of the exponent lists, padded with zeros. -/
def eadd : List ℕ → List ℕ → List ℕ
  | [], f => f
  | e, [] => e
  | a :: e, b :: f => (a + b) :: eadd e f

lemma mono_eadd : ∀ (e f : List ℕ) (x : ℕ → ℝ), mono (eadd e f) x = mono e x * mono f x
  | [], f, x => by simp [eadd, mono]
  | a :: e, [], x => by simp [eadd, mono]
  | a :: e, b :: f, x => by
    simp only [eadd, mono, mono_eadd e f, pow_add]
    ring

/-- Sum of two polynomials. -/
def add (p q : MvPoly) : MvPoly := p ++ q

lemma ev_add (p q : MvPoly) (x : ℕ → ℝ) : ev (add p q) x = ev p x + ev q x := by
  simp [ev, add]

/-- A fraction times a polynomial. -/
def smul (c : ℚ) (p : MvPoly) : MvPoly := p.map fun t => (c * t.1, t.2)

lemma ev_smul (c : ℚ) : ∀ (p : MvPoly) (x : ℕ → ℝ), ev (smul c p) x = c * ev p x
  | [], x => by simp [smul]
  | t :: p, x => by
    have := ev_smul c p x
    simp only [smul, List.map_cons, ev_cons] at this ⊢
    rw [this]; push_cast; ring

/-- One term times a polynomial. -/
def mulTerm (t : ℚ × List ℕ) (q : MvPoly) : MvPoly :=
  q.map fun s => (t.1 * s.1, eadd t.2 s.2)

lemma ev_mulTerm (t : ℚ × List ℕ) :
    ∀ (q : MvPoly) (x : ℕ → ℝ), ev (mulTerm t q) x = t.1 * mono t.2 x * ev q x
  | [], x => by simp [mulTerm]
  | s :: q, x => by
    have := ev_mulTerm t q x
    simp only [mulTerm, List.map_cons, ev_cons] at this ⊢
    rw [this, mono_eadd]; push_cast; ring

/-- Product of two polynomials. -/
def mul : MvPoly → MvPoly → MvPoly
  | [], _ => []
  | t :: p, q => mulTerm t q ++ mul p q

lemma ev_mul : ∀ (p q : MvPoly) (x : ℕ → ℝ), ev (mul p q) x = ev p x * ev q x
  | [], q, x => by simp [mul]
  | t :: p, q, x => by
    have h := ev_add (mulTerm t q) (mul p q) x
    simp only [add] at h
    simp only [mul, h, ev_mulTerm, ev_mul p q x, ev_cons]
    ring

/-- The partial derivative of the monomial `e` in variable `i`: the factor `eᵢ` and the
exponents with `eᵢ` lowered by one. -/
def dmono : ℕ → List ℕ → ℕ × List ℕ
  | _, [] => (0, [])
  | 0, k :: e => (k, (k - 1) :: e)
  | i + 1, k :: e => ((dmono i e).1, k :: (dmono i e).2)

/-- The partial derivative of `p` in variable `i`. -/
def pd (i : ℕ) (p : MvPoly) : MvPoly :=
  p.map fun t => (t.1 * (dmono i t.2).1, (dmono i t.2).2)

lemma dmono_fst_of_le : ∀ (i : ℕ) (e : List ℕ), e.length ≤ i → (dmono i e).1 = 0
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, k :: e, h => by simp at h
  | i + 1, k :: e, h => by
    simp only [dmono]
    exact dmono_fst_of_le i e (by simpa using h)

/-- **The chain rule for a monomial**: along `y(t)` with `yᵢ'(t)` the derivative of each
coordinate, the derivative of `mono e (y t)` is `Σᵢ eᵢ · mono (e − 1ᵢ) (y t) · yᵢ'`. -/
theorem hasDerivAt_mono : ∀ (e : List ℕ) {y : ℝ → ℕ → ℝ} {y' : ℕ → ℝ} {t : ℝ},
    (∀ i, HasDerivAt (fun s => y s i) (y' i) t) →
    HasDerivAt (fun s => mono e (y s))
      (∑ i ∈ range e.length, ((dmono i e).1 : ℝ) * mono (dmono i e).2 (y t) * y' i) t
  | [], y, y', t, _ => by simpa [mono] using hasDerivAt_const t (1 : ℝ)
  | k :: e, y, y', t, hy => by
    have ih := hasDerivAt_mono e (y := fun s i => y s (i + 1)) (y' := fun i => y' (i + 1))
      (t := t) fun i => hy (i + 1)
    have h := ((hy 0).pow k).mul ih
    simp only [mono]
    convert h using 1
    rw [List.length_cons, sum_range_succ', mul_sum]
    simp only [dmono, mono, Pi.pow_apply]
    rw [add_comm]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring

/-- The same chain rule, summed over any `N` at least the number of exponents. -/
theorem hasDerivAt_mono_le (e : List ℕ) {N : ℕ} (hN : e.length ≤ N) {y : ℝ → ℕ → ℝ}
    {y' : ℕ → ℝ} {t : ℝ} (hy : ∀ i, HasDerivAt (fun s => y s i) (y' i) t) :
    HasDerivAt (fun s => mono e (y s))
      (∑ i ∈ range N, ((dmono i e).1 : ℝ) * mono (dmono i e).2 (y t) * y' i) t := by
  rw [← sum_range_add_sum_Ico _ hN]
  have hz : ∑ i ∈ Ico e.length N, ((dmono i e).1 : ℝ) * mono (dmono i e).2 (y t) * y' i = 0 :=
    sum_eq_zero fun i hi => by
      rw [dmono_fst_of_le i e (mem_Ico.1 hi).1]
      simp
  rw [hz, add_zero]
  exact hasDerivAt_mono e hy

/-- The largest number of exponents in a term of `p`. -/
def maxLen (p : MvPoly) : ℕ := (p.map fun t => t.2.length).foldr max 0

lemma length_le_maxLen : ∀ (p : MvPoly) (t : ℚ × List ℕ), t ∈ p → t.2.length ≤ maxLen p
  | [], _, h => by simp at h
  | s :: p, t, h => by
    simp only [maxLen, List.map_cons, List.foldr_cons] at ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (length_le_maxLen p t h).trans (le_max_right _ _)

/-- **The chain rule for a polynomial**: if `maxLen p ≤ N`, the derivative of `ev p (y t)` is
`Σᵢ<N ev (pd i p) (y t) · yᵢ'(t)`. -/
theorem hasDerivAt_ev (p : MvPoly) {N : ℕ} (hN : maxLen p ≤ N) {y : ℝ → ℕ → ℝ}
    {y' : ℕ → ℝ} {t : ℝ} (hy : ∀ i, HasDerivAt (fun s => y s i) (y' i) t) :
    HasDerivAt (fun s => ev p (y s)) (∑ i ∈ range N, ev (pd i p) (y t) * y' i) t := by
  induction p with
  | nil => simpa [pd] using hasDerivAt_const t (0 : ℝ)
  | cons s p ih =>
    have hs : s.2.length ≤ N := (length_le_maxLen _ s (by simp)).trans hN
    have hp : maxLen p ≤ N := by
      refine le_trans ?_ hN
      simp only [maxLen, List.map_cons, List.foldr_cons]
      exact le_max_right _ _
    have h : HasDerivAt (fun r => (s.1 : ℝ) * mono s.2 (y r) + ev p (y r))
        ((s.1 : ℝ) * ∑ i ∈ range N, ((dmono i s.2).1 : ℝ) * mono (dmono i s.2).2 (y t) * y' i +
          ∑ i ∈ range N, ev (pd i p) (y t) * y' i) t :=
      ((hasDerivAt_mono_le s.2 hs hy).const_mul (s.1 : ℝ)).add (ih hp)
    rw [show (fun r => ev (s :: p) (y r)) = fun r => (s.1 : ℝ) * mono s.2 (y r) + ev p (y r)
      from funext fun r => ev_cons s p (y r)]
    refine HasDerivAt.congr_deriv h ?_
    simp only [pd, List.map_cons, ev_cons, add_mul, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by push_cast; ring

/-- The exponent list without its trailing zeros (the same monomial). -/
def trim : List ℕ → List ℕ
  | [] => []
  | k :: e => if k = 0 ∧ trim e = [] then [] else k :: trim e

lemma mono_trim : ∀ (e : List ℕ) (x : ℕ → ℝ), mono (trim e) x = mono e x
  | [], x => rfl
  | k :: e, x => by
    have ih := mono_trim e (fun i => x (i + 1))
    by_cases h : k = 0 ∧ trim e = []
    · obtain ⟨rfl, he⟩ := h
      rw [he] at ih
      simp only [trim, he, and_self, ↓reduceIte, mono, pow_zero, one_mul]
      simpa [mono] using ih
    · simp only [trim, h, ↓reduceIte, mono, ih]

/-- The coefficient of the monomial `e` (exponents without trailing zeros) in `p`. -/
def coeff (p : MvPoly) (e : List ℕ) : ℚ :=
  (p.map fun t => if trim t.2 = e then t.1 else 0).sum

/-- The monomials of `p`, without trailing zeros. -/
def keys (p : MvPoly) : List (List ℕ) := p.map fun t => trim t.2

/-- **`ev` from the coefficients**: for any finite set `S` holding the monomials of `p`,
`ev p x = Σ_{e ∈ S} coeff p e · mono e x`. -/
theorem ev_eq_sum_coeff (p : MvPoly) (S : Finset (List ℕ)) (hS : ∀ e ∈ keys p, e ∈ S)
    (x : ℕ → ℝ) : ev p x = ∑ e ∈ S, (coeff p e : ℝ) * mono e x := by
  induction p with
  | nil => simp [coeff]
  | cons t p ih =>
    have ht : trim t.2 ∈ S := hS _ (by simp [keys])
    have hp : ∀ e ∈ keys p, e ∈ S := fun e he => hS e (by simp only [keys] at he ⊢; simp [he])
    rw [ev_cons, ih hp]
    simp only [coeff, List.map_cons, List.sum_cons]
    push_cast
    simp only [add_mul, sum_add_distrib]
    congr 1
    simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, ite_mul, zero_mul, sum_ite_eq, ht,
      ↓reduceIte, mono_trim]

/-- Do `p` and `q` have the same coefficients? -/
def eqv (p q : MvPoly) : Bool :=
  (keys p ++ keys q).all fun e => coeff p e == coeff q e

/-- **Same coefficients, same values**: `eqv p q` gives `ev p x = ev q x` at every `x`. -/
theorem ev_eq_of_eqv {p q : MvPoly} (h : eqv p q = true) (x : ℕ → ℝ) : ev p x = ev q x := by
  have hc : ∀ e ∈ keys p ++ keys q, coeff p e = coeff q e := by
    intro e he
    have := List.all_eq_true.1 h e he
    simpa using this
  set S := (keys p ++ keys q).toFinset
  rw [ev_eq_sum_coeff p S (fun e he => by simp [S, he]),
    ev_eq_sum_coeff q S (fun e he => by simp [S, he])]
  exact sum_congr rfl fun e he => by rw [hc e (by simpa [S] using he)]

/-- The Gram polynomial `z(x)ᵀ Q z(x)` of the monomials `z` and the matrix `Q`. -/
def gram {m : ℕ} (z : Fin m → List ℕ) (Q : Matrix (Fin m) (Fin m) ℚ) : MvPoly :=
  (List.finRange m).flatMap fun a => (List.finRange m).map fun b => (Q a b, eadd (z a) (z b))

lemma ev_flatMap {α : Type} (l : List α) (f : α → MvPoly) (x : ℕ → ℝ) :
    ev (l.flatMap f) x = (l.map fun a => ev (f a) x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ev_add (f a) (l.flatMap f) x
    simp only [add] at h
    simp [List.flatMap_cons, h, ih]

lemma ev_map {α : Type} (l : List α) (f : α → ℚ × List ℕ) (x : ℕ → ℝ) :
    ev (l.map f) x = (l.map fun a => ((f a).1 : ℝ) * mono (f a).2 x).sum := by
  simp [ev, Function.comp_def]

/-- **The Gram polynomial is the quadratic form**: `ev (gram z Q) x = z(x)ᵀ Q z(x)`, with
`z(x)ₐ = mono (z a) x`. -/
theorem ev_gram {m : ℕ} (z : Fin m → List ℕ) (Q : Matrix (Fin m) (Fin m) ℚ) (x : ℕ → ℝ) :
    ev (gram z Q) x = quadForm (Q.map (Rat.cast : ℚ → ℝ)) (fun a => mono (z a) x) := by
  simp only [gram, ev_flatMap, ev_map, mono_eadd, ← Fin.sum_univ_def, quadForm,
    dotProduct, Matrix.mulVec, Matrix.map_apply]
  exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

/-- The constant polynomial `c`. -/
def const (c : ℚ) : MvPoly := [(c, [])]

@[simp] lemma ev_const (c : ℚ) (x : ℕ → ℝ) : ev (const c) x = c := by
  simp [const, ev_cons, mono]

/-- The `k`-th power of `p`. -/
def pow (p : MvPoly) : ℕ → MvPoly
  | 0 => const 1
  | k + 1 => mul p (pow p k)

lemma ev_pow (p : MvPoly) (x : ℕ → ℝ) : ∀ k, ev (pow p k) x = ev p x ^ k
  | 0 => by simp [pow]
  | k + 1 => by rw [pow, ev_mul, ev_pow p x k, pow_succ']

/-- The monomial `e` with each variable `xᵢ` replaced by the polynomial `fs i`. -/
def compMono : List ℕ → (ℕ → MvPoly) → MvPoly
  | [], _ => const 1
  | k :: e, fs => mul (pow (fs 0) k) (compMono e fun i => fs (i + 1))

lemma ev_compMono : ∀ (e : List ℕ) (fs : ℕ → MvPoly) (x : ℕ → ℝ),
    ev (compMono e fs) x = mono e fun i => ev (fs i) x
  | [], fs, x => by simp [compMono, mono]
  | k :: e, fs, x => by
    rw [compMono, ev_mul, ev_pow, ev_compMono e, mono]

/-- **Substitution**: `p` with each variable `xᵢ` replaced by the polynomial `fs i`. -/
def comp (p : MvPoly) (fs : ℕ → MvPoly) : MvPoly :=
  p.flatMap fun t => smul t.1 (compMono t.2 fs)

/-- The value of a substitution is the value of `p` at the values of the `fs i`. -/
theorem ev_comp (p : MvPoly) (fs : ℕ → MvPoly) (x : ℕ → ℝ) :
    ev (comp p fs) x = ev p fun i => ev (fs i) x := by
  rw [comp, ev_flatMap]
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [List.map_cons, List.sum_cons, ev_smul, ev_compMono, ev_cons] at ih ⊢
    rw [ih]

end MvPoly

end Englib
