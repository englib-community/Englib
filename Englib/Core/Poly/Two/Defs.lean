/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Defs

/-!
# Polynomials in two variables, with exact derivatives and integrals: definitions

The definitions of `Englib.Core.Poly.Two` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Poly2

open Poly

/-- Sum. -/
def add : List (List Rat) → List (List Rat) → List (List Rat)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Poly.add a b :: add p q

/-- A number times a polynomial. -/
def smul (k : Rat) (p : List (List Rat)) : List (List Rat) := p.map (Poly.smul k)

/-- A polynomial in `y` alone times `p`. -/
def mulY (q : List Rat) (p : List (List Rat)) : List (List Rat) := p.map (Poly.mul q)

/-- Product. -/
def mul : List (List Rat) → List (List Rat) → List (List Rat)
  | [], _ => []
  | q :: p, r => add (mulY q r) ([] :: mul p r)

/-- Partial derivative in `x`: for `q + x p`, it is `p + x (dx p)`. -/
def dx : List (List Rat) → List (List Rat)
  | [] => []
  | _ :: p => add p ([] :: dx p)

/-- Partial derivative in `y`. -/
def dy (p : List (List Rat)) : List (List Rat) := p.map Poly.deriv

/-- The polynomial in `y` along the line `x = a`. -/
def atX : List (List Rat) → Rat → List Rat
  | [], _ => []
  | q :: p, a => Poly.add q (Poly.smul a (atX p a))

/-- The polynomial in `x` along the line `y = b`. -/
def atY : List (List Rat) → Rat → List Rat
  | [], _ => []
  | q :: p, b => evQ q b :: atY p b

/-- Every coefficient is 0. -/
def isZero (p : List (List Rat)) : Bool := p.all fun q => q.all (· == 0)

/-- The integral in `y` from `y₀` to `y₁` of each row: a polynomial in `x`. -/
def rowInts (p : List (List Rat)) (y₀ y₁ : Rat) : List Rat := p.map fun q => integralQ q y₀ y₁

/-- The integral over the rectangle `[x₀, x₁] × [y₀, y₁]`, computed with fractions. -/
def intRect (p : List (List Rat)) (x₀ x₁ y₀ y₁ : Rat) : Rat := integralQ (rowInts p y₀ y₁) x₀ x₁

end Poly2

end Englib

