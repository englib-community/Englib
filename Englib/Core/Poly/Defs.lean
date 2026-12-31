/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Polynomials with fraction coefficients, and their exact integrals: definitions

The definitions of `Englib.Core.Poly` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Poly

/-- Value of the polynomial `p` at the fraction `x`. -/
def evQ : List Rat → Rat → Rat
  | [], _ => 0
  | c :: p, x => c + x * evQ p x

/-- Sum of two polynomials. -/
def add : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- A number times a polynomial. -/
def smul (k : Rat) (p : List Rat) : List Rat := p.map (k * ·)

/-- Product of two polynomials. -/
def mul : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- The antiderivative of `x^k (c₀ + c₁ x + …)` without its factor `x^(k+1)`: the coefficients
`cⱼ / (k + j + 1)`. -/
def antiAux : Nat → List Rat → List Rat
  | _, [] => []
  | k, c :: p => (c / (k + 1)) :: antiAux (k + 1) p

/-- The antiderivative of `p` that is 0 at 0. -/
def anti (p : List Rat) : List Rat := 0 :: antiAux 0 p

/-- The derivative of a polynomial: for `c + x p`, it is `p + x p'`. -/
def deriv : List Rat → List Rat
  | [] => []
  | _ :: p => add p (0 :: deriv p)

/-- The integral of `p` from `a` to `b`, computed with fractions. -/
def integralQ (p : List Rat) (a b : Rat) : Rat := evQ (anti p) b - evQ (anti p) a

end Poly

end Englib

