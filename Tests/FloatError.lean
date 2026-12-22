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
(`Float.Horner.err`, `Float.TSum.err`); the checker's bounds (`hornerErrUp`, `sumErrUp`,
`dotErrUp`) are those of the Python producer, and at least the actual errors. The polynomial
`(x − 1)⁷`, expanded, near `x = 1`, is the classical ill-conditioned case: the computed value is
far from the exact one in relative terms, and still within the bound.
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

-- the checker's bounds, equal to the Python producer's (`float_error_bound`) to 40 decimals
/-- `⌊10⁴⁰ e⌋` of an optional bound. -/
def dec40 (e : Option ℚ) : Option ℤ := e.map fun q => (q * 10 ^ 40).floor

#guard dec40 (hornerErrUp Fmt.binary64 x7 p7) = some 1996632696955289034651603793
#guard dec40 (sumErrUp Fmt.binary64 (List.replicate 10 x1)) = some 9993091423798894922974701
#guard dec40 (dotErrUp Fmt.binary64 [1, 2, 3] [x1, fl (2 / 10), fl (3 / 10)]) =
  some 4664454586467137502787082
-- 60000 + 60000 overflows binary16
#guard sumErrUp Fmt.binary16 [60000, 60000] = none
-- the checker's bounds are at least the actual errors of the runs above
#guard (hornerErrUp Fmt.binary64 x7 p7).all (|hornerFl x7 p7 - hornerEval x7 p7| ≤ ·)
#guard (sumErrUp Fmt.binary64 lost).all (|sumFl lost - lost.sum| ≤ ·)
#guard dotErrUp Fmt.binary64 [1, 2] [3] = none  -- lengths differ
