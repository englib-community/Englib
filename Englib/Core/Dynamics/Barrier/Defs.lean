/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.SOSDiscrete.Defs

/-!
# Barrier certificates by sums of squares: definitions

The definitions of `Englib.Core.Dynamics.Barrier` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.Barrier

open Englib.MvPoly

/-- A sum of squares as a Gram form: monomials `z` and the factors of `Q = L diag(D) Lᵀ`; the
polynomial is `z(x)ᵀ Q z(x)`, nonnegative everywhere when `D ≥ 0`. -/
structure Form where
  /-- Number of monomials. -/
  m : Nat
  /-- The monomials (exponents of `x₀, x₁, …`). -/
  z : Fin m → List Nat
  /-- The factor `L`. -/
  L : Fin m → Fin m → Rat
  /-- The diagonal `D`. -/
  D : Fin m → Rat

/-- The polynomial `z(x)ᵀ Q z(x)`. -/
def Form.poly (s : Form) : MvPoly := gramQ s.z (MatQ.ldl s.L s.D)

/-- No entry of `D` is negative. -/
def Form.nonneg (s : Form) : Bool := (List.finRange s.m).all fun i => decide (0 ≤ s.D i)

/-- A set of states `{x | g(x) ≥ 0 for every g}` with what shows the sign of `B` on it: a sum of
squares `s` for each `g`, and one more for what is left. -/
structure Region where
  /-- The polynomials `g` of the set, each with its multiplier `s`. -/
  parts : List (MvPoly × Form)
  /-- The sum of squares that is left. -/
  gram : Form

/-- `Σ s g` over the polynomials of the set. -/
def Region.weighted (R : Region) : MvPoly := R.parts.flatMap fun p => mul p.2.poly p.1

/-- Every multiplier and the rest are sums of squares. -/
def Region.nonneg (R : Region) : Bool := R.gram.nonneg && R.parts.all fun p => p.2.nonneg

/-- A barrier certificate. -/
structure Cert where
  /-- The barrier function, a polynomial. -/
  B : MvPoly
  /-- The rate `λ` in `dB/dt ≤ λ B` (or `B(f(x)) ≤ λ B(x)` in discrete time). -/
  lambda : Rat
  /-- The margin: `B ≥ ε` on every unsafe set. -/
  eps : Rat
  /-- The sets the motion may start in: `B ≤ 0` on each. -/
  initial : List Region
  /-- The sets it must never enter: `B ≥ ε` on each. -/
  unsafeSets : List Region
  /-- The sum of squares that shows that `B` does not grow faster than `λ B`. -/
  decrease : Form

/-- `−B − Σ s g`, to be a sum of squares: then `B ≤ 0` on the set. -/
def Cert.initialPoly (c : Cert) (R : Region) : MvPoly := smul (-1) (add c.B R.weighted)

/-- `B − ε − Σ s g`, to be a sum of squares: then `B ≥ ε` on the set. -/
def Cert.unsafePoly (c : Cert) (R : Region) : MvPoly :=
  add (add c.B (const (-c.eps))) (smul (-1) R.weighted)

/-- `λ B − dB/dt`, or in discrete time `λ B(x) − B(f(x))`, to be a sum of squares. -/
def Cert.decreasePoly {n : Nat} (c : Cert) (discrete : Bool) (f : Fin n → MvPoly) : MvPoly :=
  add (smul c.lambda c.B) (smul (-1) (if discrete then comp c.B (fext f) else lie c.B f))

/-- The conditions of the certificate, as a computation. -/
def Cert.ok {n : Nat} (c : Cert) (discrete : Bool) (f : Fin n → MvPoly) : Bool :=
  decide (0 < c.eps) && (!discrete || decide (0 ≤ c.lambda)) &&
    (c.initial.all fun R => R.nonneg && eqv (c.initialPoly R) R.gram.poly) &&
    (c.unsafeSets.all fun R => R.nonneg && eqv (c.unsafePoly R) R.gram.poly) &&
    c.decrease.nonneg && eqv (c.decreasePoly discrete f) c.decrease.poly

end Englib.Barrier
