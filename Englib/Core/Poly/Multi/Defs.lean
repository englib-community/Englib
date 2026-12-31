/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Polynomials in any number of variables, with exact identities: definitions

The definitions of `Englib.Core.Poly.Multi` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- A polynomial in the variables `x₀, x₁, …`: a list of terms `(coefficient, exponents)`. -/
abbrev MvPoly := List (Rat × List Nat)

namespace MvPoly

/-- Exponents of a product: the sum of the exponent lists, padded with zeros. -/
def eadd : List Nat → List Nat → List Nat
  | [], f => f
  | e, [] => e
  | a :: e, b :: f => (a + b) :: eadd e f

/-- Sum of two polynomials. -/
def add (p q : MvPoly) : MvPoly := p ++ q

/-- A fraction times a polynomial. -/
def smul (c : Rat) (p : MvPoly) : MvPoly := p.map fun t => (c * t.1, t.2)

/-- One term times a polynomial. -/
def mulTerm (t : Rat × List Nat) (q : MvPoly) : MvPoly :=
  q.map fun s => (t.1 * s.1, eadd t.2 s.2)

/-- Product of two polynomials. -/
def mul : MvPoly → MvPoly → MvPoly
  | [], _ => []
  | t :: p, q => mulTerm t q ++ mul p q

/-- The partial derivative of the monomial `e` in variable `i`: the factor `eᵢ` and the
exponents with `eᵢ` lowered by one. -/
def dmono : Nat → List Nat → Nat × List Nat
  | _, [] => (0, [])
  | 0, k :: e => (k, (k - 1) :: e)
  | i + 1, k :: e => ((dmono i e).1, k :: (dmono i e).2)

/-- The partial derivative of `p` in variable `i`. -/
def pd (i : Nat) (p : MvPoly) : MvPoly :=
  p.map fun t => (t.1 * (dmono i t.2).1, (dmono i t.2).2)

/-- The largest number of exponents in a term of `p`. -/
def maxLen (p : MvPoly) : Nat := (p.map fun t => t.2.length).foldr max 0

/-- The exponent list without its trailing zeros (the same monomial). -/
def trim : List Nat → List Nat
  | [] => []
  | k :: e => if k = 0 ∧ trim e = [] then [] else k :: trim e

/-- The coefficient of the monomial `e` (exponents without trailing zeros) in `p`. -/
def coeff (p : MvPoly) (e : List Nat) : Rat :=
  (p.map fun t => if trim t.2 = e then t.1 else 0).sum

/-- The monomials of `p`, without trailing zeros. -/
def keys (p : MvPoly) : List (List Nat) := p.map fun t => trim t.2

/-- Do `p` and `q` have the same coefficients? -/
def eqv (p q : MvPoly) : Bool :=
  (keys p ++ keys q).all fun e => coeff p e == coeff q e

/-- The constant polynomial `c`. -/
def const (c : Rat) : MvPoly := [(c, [])]

/-- The `k`-th power of `p`. -/
def pow (p : MvPoly) : Nat → MvPoly
  | 0 => const 1
  | k + 1 => mul p (pow p k)

/-- The monomial `e` with each variable `xᵢ` replaced by the polynomial `fs i`. -/
def compMono : List Nat → (Nat → MvPoly) → MvPoly
  | [], _ => const 1
  | k :: e, fs => mul (pow (fs 0) k) (compMono e fun i => fs (i + 1))

/-- **Substitution**: `p` with each variable `xᵢ` replaced by the polynomial `fs i`. -/
def comp (p : MvPoly) (fs : Nat → MvPoly) : MvPoly :=
  p.flatMap fun t => smul t.1 (compMono t.2 fs)

/-- The Gram polynomial `z(x)ᵀ Q z(x)` of the monomials `z` and the matrix `Q` (as a function).
Over `Rat`, the model's `gram` (`gramQ_eq`); written by hand. -/
def gramQ {m : Nat} (z : Fin m → List Nat) (Q : Fin m → Fin m → Rat) : MvPoly :=
  (List.finRange m).flatMap fun a => (List.finRange m).map fun b => (Q a b, eadd (z a) (z b))

end MvPoly

end Englib
