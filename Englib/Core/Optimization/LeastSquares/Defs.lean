/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Linear.SparseCheck

/-!
# Least-squares adjustment: definitions

The definitions of `Englib.Core.Optimization.LeastSquares` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.LeastSquares

open Englib.SparseSolve

/-- One measure: a linear expression with whole coefficients, the value read and its weight. -/
structure Measure where
  /-- The expression, as pairs (unknown, coefficient). -/
  terms : Row
  /-- The value read. -/
  value : Rat
  /-- The weight: the variance of the measure is a common unit divided by it. -/
  weight : Nat

/-- Add what a measure contributes to the matrix of the normal equations. -/
def addMatrix (K : Array Row) (m : Measure) : Array Row :=
  m.terms.foldl (fun K p =>
    K.modify p.1 fun row => m.terms.map (fun q => (q.1, (m.weight : Int) * p.2 * q.2)) ++ row) K

/-- The matrix `Aᵀ W A` of the normal equations of `n` unknowns, by rows. -/
def matrix (n : Nat) (ms : List Measure) : Array Row :=
  ms.foldl addMatrix (Array.replicate n [])

/-- Add what a measure contributes to the right-hand side. -/
def addRhs (f : Array Rat) (m : Measure) : Array Rat :=
  m.terms.foldl (fun f p => f.modify p.1 fun s => s + (m.weight : Rat) * (p.2 : Rat) * m.value) f

/-- The right-hand side `Aᵀ W b`. -/
def rhs (n : Nat) (ms : List Measure) : Array Rat := ms.foldl addRhs (Array.replicate n 0)

/-- The values of an array, and 0 beyond it. -/
def ofArray (a : Array Rat) : Nat → Rat := fun i => a.getD i 0

/-- Whether `e` bounds the error of `v` as an answer of `K u = f`, `μ` being the least stiffness of
`K`. -/
def errorOk (K : Array Row) (μ : Rat) (f v : Nat → Rat) (e : Rat) : Bool :=
  decide (0 ≤ e) && decide (resid2 K 1 f v ≤ μ * μ * (e * e))

/-- The check of the matrix: every index is an unknown, and the factor `L` shows that the form of
`K` is at least `m / cK` times the squared length. -/
def stiffOk (K : Array Row) (cK m cL : Int) (L : List Row) : Bool :=
  decide (0 < cK) && decide (0 < m) && decide (0 ≤ cL) &&
  (List.range K.size).all (fun i => (K.getD i []).all fun p => decide (p.1 < K.size)) &&
  psdOk (eTerms K cK m cL L)

end Englib.LeastSquares
