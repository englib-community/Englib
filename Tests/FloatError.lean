/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Float.Error

/-!
# Tests: rounding errors of Horner's rule and of sums

Horner's rule and a recursive sum run in `binary64` with the rounding of IEEE 754
(`Float.Binary.roundRaw`), compared with the exact values: the error is within the proved bounds
(`Float.Horner.err`, `Float.TSum.err`). The polynomial `(x − 1)⁷`, expanded, near `x = 1`, is
the classical ill-conditioned case: the computed value is far from the exact one in relative terms,
and still within the bound.
-/

open Englib.Float

/-- Rounding to nearest in `binary64`. -/
def fl (x : ℚ) : ℚ := (Binary.mk 53 1023).roundRaw x

/-- Horner's rule in `binary64`, a product and a sum rounded at each step. -/
def hornerFl (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | a :: as => fl (fl (hornerFl x as * x) + a)

/-- The bound of `Horner.err` in `binary64`. -/
def hornerErr (x : ℚ) (as : List ℚ) : ℚ :=
  let F := Fmt.binary64
  ((1 + F.u) ^ (2 * (as.length - 1)) - 1) * hornerAbs x as + hornerEta F x (as.length - 1)

/-- `(x − 1)⁷` expanded, from the constant term. -/
def p7 : List ℚ := [-1, 7, -21, 35, -35, 21, -7, 1]

/-- The double nearest `1.001`, near the root. -/
def x7 : ℚ := fl (1001 / 1000)

#guard |hornerFl x7 p7 - hornerEval x7 p7| ≤ hornerErr x7 p7
-- the computed value is far from the exact one: more than 100% relative error
#guard |hornerEval x7 p7| < |hornerFl x7 p7 - hornerEval x7 p7|
/-- The double nearest `0.1`. -/
def x1 : ℚ := fl (1 / 10)

-- an ordinary case: 1 + x + x² + … + x⁹ at x = 0.1
#guard |hornerFl x1 (List.replicate 10 1) - hornerEval x1 (List.replicate 10 1)| ≤
  hornerErr x1 (List.replicate 10 1)

/-- A recursive sum in `binary64`, from the left. -/
def sumFl : List ℚ → ℚ
  | [] => 0
  | a :: l => l.foldl (fun s b => fl (s + b)) a

/-- The bound of `TSum.err` in `binary64` for `k` terms of absolute values summing to `A`. -/
def sumErr (k : ℕ) (A : ℚ) : ℚ :=
  let F := Fmt.binary64
  ((1 + F.u) ^ (k - 1) - 1) * A + (k - 1 : ℕ) * (1 + F.u) ^ (k - 1) * F.eta

/-- `1, 2⁻⁵³, 2⁻⁵³, …`: each small term is lost when added to 1 from the left. -/
def lost : List ℚ := 1 :: List.replicate 20 (1 / 2 ^ 53)

#guard sumFl lost = 1
#guard |sumFl lost - lost.sum| ≤ sumErr lost.length (lost.map abs).sum
