/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Multi.Defs

/-!
# Manufactured solutions of linear differential operators: definitions

The definitions of `Englib.Core.Verification.Manufactured` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Verification

namespace Manufactured

open MvPoly

/-- The partial derivative of `p` in variable `i`, taken `k` times. -/
def pdIter (i : Nat) : Nat → MvPoly → MvPoly
  | 0, p => p
  | k + 1, p => pdIter i k (pd i p)

/-- The derivative of `p` with the orders `α`, the first of them for variable `i`, the next for
variable `i + 1`, and so on. -/
def pdMultiFrom : Nat → List Nat → MvPoly → MvPoly
  | _, [], p => p
  | i, k :: α, p => pdMultiFrom (i + 1) α (pdIter i k p)

/-- The derivative `D^α p` of the multi-index `α` (orders of `x₀, x₁, …`; missing ones are `0`):
`α₀` times in `x₀`, then `α₁` times in `x₁`, and so on. -/
def pdMulti (α : List Nat) (p : MvPoly) : MvPoly := pdMultiFrom 0 α p

/-- One term `a(x) D^α` of a linear differential operator: its coefficient polynomial and its
multi-index. -/
abbrev OpTerm := MvPoly × List Nat

/-- A linear differential operator with polynomial coefficients, `L = Σ a_k(x) D^{α_k}`. -/
abbrev Operator := List OpTerm

/-- One term of an operator applied to the polynomial `u`: `a · D^α u`. -/
def applyTerm (t : OpTerm) (u : MvPoly) : MvPoly := mul t.1 (pdMulti t.2 u)

/-- The operator applied to the polynomial `u`: the polynomial `L u`. -/
def apply (L : Operator) (u : MvPoly) : MvPoly := L.flatMap fun t => applyTerm t u

/-- **The check of a manufactured solution**: `L u` and the source `f` have the same
coefficients. -/
def Solves (L : Operator) (u f : MvPoly) : Prop := eqv (apply L u) f = true

instance (L : Operator) (u f : MvPoly) : Decidable (Solves L u f) := by
  unfold Solves; infer_instance

/-- Is the polynomial `p` zero (all its coefficients)? -/
def isZero (p : MvPoly) : Bool := eqv p []

/-- The positions of the terms of `L` that vanish on `u` (`a · D^α u = 0`): a solution does not
exercise them. -/
def idleTerms (L : Operator) (u : MvPoly) : List Nat :=
  (L.zipIdx.filter fun t => isZero (applyTerm t.1 u)).map (·.2)

/-- The polynomial `xᵢ`. -/
def var (i : Nat) : MvPoly := [(1, List.replicate i 0 ++ [1])]

/-- The polynomial `p` with the variable `xᵢ` replaced by the number `c`: `p` on the plane
`xᵢ = c`. -/
def restrict (i : Nat) (c : Rat) (p : MvPoly) : MvPoly :=
  comp p fun j => if j = i then const c else var j

/-- A boundary condition on the face `xᵢ = c` of a box: `alpha · u + beta · ∂u/∂n = g` there,
with `∂u/∂n = normal · ∂u/∂xᵢ` (`normal` is `-1` on a lower face and `1` on an upper one, the
outward direction). A Dirichlet condition has `alpha = 1`, `beta = 0`; a Neumann condition
`alpha = 0`, `beta = 1`. -/
structure Face where
  /-- The variable held fixed on the face. -/
  i : Nat
  /-- Its value on the face. -/
  c : Rat
  /-- The sign of the outward normal along `xᵢ`. -/
  normal : Rat
  /-- The factor of `u`. -/
  alpha : Rat
  /-- The factor of the normal derivative. -/
  beta : Rat
  /-- The boundary data. -/
  g : MvPoly

/-- The left side of a boundary condition as a polynomial on the whole space:
`alpha · u + beta · normal · ∂u/∂xᵢ`. -/
def Face.lhs (F : Face) (u : MvPoly) : MvPoly :=
  add (smul F.alpha u) (smul (F.beta * F.normal) (pd F.i u))

/-- **The check of a boundary condition**: on the plane `xᵢ = c`, the left side and the data `g`
have the same coefficients. -/
def Face.Holds (F : Face) (u : MvPoly) : Prop :=
  eqv (restrict F.i F.c (F.lhs u)) (restrict F.i F.c F.g) = true

instance (F : Face) (u : MvPoly) : Decidable (F.Holds u) := by
  unfold Face.Holds; infer_instance

end Manufactured

end Verification

end Englib
