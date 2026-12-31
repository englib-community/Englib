/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Explicit time steps: definitions

The definitions of `Englib.Core.Dynamics.CentralDifference` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace CentralDiff

/-- An entry of a symmetric stiffness matrix: row `i`, column `j`, value `v`. It stands for both
`K i j` and `K j i` (once if `i = j`). -/
abbrev Entry := Nat × Nat × Rat

/-- The absolute value of a fraction. -/
def absR (q : Rat) : Rat := if q < 0 then -q else q

/-- One entry added to the running sums of absolute values of the rows: at row `i`, and at
row `j` too if `j ≠ i`. -/
def addAbs (A : Array Rat) (e : Entry) : Array Rat :=
  let a := absR e.2.2
  let B := A.modify e.1 (· + a)
  if e.1 = e.2.1 then B else B.modify e.2.1 (· + a)

/-- The sum of the absolute values of each row of the stiffness matrix, in one pass over its
entries. -/
def rowAbs (n : Nat) (E : List Entry) : Array Rat := E.foldl addAbs (Array.replicate n 0)

/-- The check of a time step `dt` for lumped masses `m`, given the row sums `r`: every index in
range, every mass positive, and `dt² rᵢ < 4 mᵢ` for every row `i`. -/
def stepOkWith (m : Array Rat) (E : List Entry) (dt : Rat) (r : Array Rat) : Bool :=
  E.all (fun e => decide (e.1 < m.size) && decide (e.2.1 < m.size)) &&
    (List.range m.size).all fun i =>
      decide (0 < m.getD i 0) && decide (dt * dt * r.getD i 0 < 4 * m.getD i 0)

/-- The check of a time step `dt` for lumped masses `m`: `stepOkWith` with the row sums of
`rowAbs`. -/
def stepOk (m : Array Rat) (E : List Entry) (dt : Rat) : Bool :=
  stepOkWith m E dt (rowAbs m.size E)

end CentralDiff

end Englib
