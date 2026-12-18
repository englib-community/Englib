/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Two.Defs

/-!
# Polynomials in three variables, with exact derivatives and integrals: definitions

The definitions of `Englib.Core.Poly.Three` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Poly3

open Poly

/-- Sum. -/
def add : List (List (List Rat)) → List (List (List Rat)) → List (List (List Rat))
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Poly2.add a b :: add p q

/-- A number times a polynomial. -/
def smul (k : Rat) (p : List (List (List Rat))) : List (List (List Rat)) := p.map (Poly2.smul k)

/-- A polynomial in `(y, z)` alone times `p`. -/
def mulYZ (q : List (List Rat)) (p : List (List (List Rat))) : List (List (List Rat)) :=
  p.map (Poly2.mul q)

/-- Product. -/
def mul : List (List (List Rat)) → List (List (List Rat)) → List (List (List Rat))
  | [], _ => []
  | q :: p, r => add (mulYZ q r) ([] :: mul p r)

/-- Partial derivative in `x`: for `q + x p`, it is `p + x (dx p)`. -/
def dx : List (List (List Rat)) → List (List (List Rat))
  | [] => []
  | _ :: p => add p ([] :: dx p)

/-- Partial derivative in `y` (the first variable of each `Poly2` part). -/
def dy (p : List (List (List Rat))) : List (List (List Rat)) := p.map Poly2.dx

/-- Partial derivative in `z` (the second variable of each `Poly2` part). -/
def dz (p : List (List (List Rat))) : List (List (List Rat)) := p.map Poly2.dy

/-- The polynomial in `(y, z)` on the plane `x = a`. -/
def atX : List (List (List Rat)) → Rat → List (List Rat)
  | [], _ => []
  | q :: p, a => Poly2.add q (Poly2.smul a (atX p a))

/-- The polynomial in `(x, z)` on the plane `y = b`. -/
def atY (p : List (List (List Rat))) (b : Rat) : List (List Rat) := p.map fun q => Poly2.atX q b

/-- The polynomial in `(x, y)` on the plane `z = c`. -/
def atZ (p : List (List (List Rat))) (c : Rat) : List (List Rat) := p.map fun q => Poly2.atY q c

/-- Every coefficient is 0. -/
def isZero (p : List (List (List Rat))) : Bool := p.all Poly2.isZero

/-- The integral over the rectangle `[y₀, y₁] × [z₀, z₁]` of each part: a polynomial in `x`. -/
def sliceInts (p : List (List (List Rat))) (y₀ y₁ z₀ z₁ : Rat) : List Rat :=
  p.map fun q => Poly2.intRect q y₀ y₁ z₀ z₁

/-- The integral over the box `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]`, computed with fractions. -/
def intBox (p : List (List (List Rat))) (x₀ x₁ y₀ y₁ z₀ z₁ : Rat) : Rat :=
  integralQ (sliceInts p y₀ y₁ z₀ z₁) x₀ x₁

end Poly3

end Englib

