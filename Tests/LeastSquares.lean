/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Optimization.LeastSquares.Defs

/-!
# Tests: least-squares adjustment

The normal equations of two readings of one length, and of a difference.
-/

open Englib.LeastSquares

/-- Two readings of one length, the second with twice the weight. -/
def readings : List Measure :=
  [{ terms := [(0, 1)], value := 1000, weight := 1 },
   { terms := [(0, 1)], value := 1003, weight := 2 }]

#guard (matrix 1 readings).getD 0 [] == [(0, 2), (0, 1)]
#guard rhs 1 readings == #[3006]
-- a difference x₁ − x₀ gives the pattern (+, −; −, +)
#guard (matrix 2 [{ terms := [(1, 1), (0, -1)], value := 5, weight := 3 }]) ==
  #[[(1, -3), (0, 3)], [(1, 3), (0, -3)]]
#guard rhs 2 [{ terms := [(1, 1), (0, -1)], value := 5, weight := 3 }] == #[-15, 15]
-- 1002 solves 3 u = 3006 exactly
#guard errorOk (matrix 1 readings) 3 (ofArray (rhs 1 readings)) (ofArray #[1002]) 0
#guard !errorOk (matrix 1 readings) 3 (ofArray (rhs 1 readings)) (ofArray #[1001]) 0
#guard errorOk (matrix 1 readings) 3 (ofArray (rhs 1 readings)) (ofArray #[1001]) 1
