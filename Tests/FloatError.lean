/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Float.Error
import Englib.Core.Accumulation.Defs
import Englib.Core.Float.Loop.Defs
import Englib.Core.Float.Cholesky.Defs
import Englib.Core.Float.Expr.Defs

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

-- triangular solves: forward and back substitution in binary64
/-- A triangular solve in `binary64`, in the form of `triScan` (the last row first): each
product rounded, the sum from `b` to the left, then the division rounded. -/
def triFl : List (List ℚ × ℚ × ℚ) → List ℚ
  | [] => []
  | (row, d, b) :: rows =>
    let xs := triFl rows
    fl ((List.zipWith (fun l y => fl (l * y)) row xs).foldl (fun s t => fl (s - t)) b / d) :: xs

/-- The largest difference of two lists. -/
def maxDiff (xs ys : List ℚ) : ℚ := (List.zipWith (fun a b => |a - b|) xs ys).foldl max 0

/-- `1` on the diagonal, the double nearest `−0.9` below. -/
def lowM : List (List ℚ) :=
  (List.range 6).map fun i => (List.range 6).map fun j =>
    if i = j then 1 else if j < i then fl (-9 / 10) else 0

/-- The double nearest `1/3` on the diagonal, the double nearest `0.7` above. -/
def upM : List (List ℚ) :=
  (List.range 6).map fun i => (List.range 6).map fun j =>
    if i = j then fl (1 / 3) else if i < j then fl (7 / 10) else 0

/-- `0.1 (k + 1)` computed in `binary64`. -/
def rhs6 : List ℚ := (List.range 6).map fun k => fl (x1 * (k + 1 : ℕ))

-- the checker's bounds, equal to the Python producer's to 40 decimals
#guard dec40 (triErrUp Fmt.binary64 (lowerRows lowM rhs6)) = some 86253988388533966995856886
#guard dec40 (triErrUp Fmt.binary64 (upperRows upM rhs6)) =
  some 10937500280888703206761191191
-- and at least the actual errors of the runs
#guard (triErrUp Fmt.binary64 (lowerRows lowM rhs6)).all
  (maxDiff (triFl (lowerRows lowM rhs6)) (triExact (lowerRows lowM rhs6)) ≤ ·)
#guard (triErrUp Fmt.binary64 (upperRows upM rhs6)).all
  (maxDiff (triFl (upperRows upM rhs6)) (triExact (upperRows upM rhs6)) ≤ ·)
-- a zero on the diagonal: no bound
#guard triErrUp Fmt.binary64 (lowerRows [[1, 0], [1, 0]] [1, 1]) = none

-- LU factorization and the two substitutions, as a straight-line program
/-- A run of a program in `binary64`: each product rounded, the sum from `b` to the left, then
the division rounded. -/
def slpFl : Array ℚ → List SlpStep → Array ℚ
  | h, [] => h
  | h, s :: rest =>
    let v := (s.terms.map fun p => fl (h.getD p.1 0 * h.getD p.2 0)).foldl
      (fun a t => fl (a - t)) (h.getD s.b 0)
    slpFl (h.push (fl (v / h.getD s.d 0))) rest

/-- A 3 × 3 system. -/
def A3 : List (List ℚ) := [[4, 3, 2], [2, 5, 1], [1, 2, 6]]
/-- Its right-hand side. -/
def b3 : List ℚ := [1, 2, 3]

-- the exact solution, and the checker's bound equal to the Python producer's to 40 decimals
#guard (luErrUp Fmt.binary64 A3 b3).map (·.1) = some [-3 / 11, 3 / 7, 31 / 77]
#guard luSolves A3 b3 [-3 / 11, 3 / 7, 31 / 77]
#guard dec40 ((luErrUp Fmt.binary64 A3 b3).map (·.2)) = some 19868508601821564265432453
#guard dec40 ((luErrUp Fmt.binary32 [[1, 1 / 2], [1 / 2, 1 / 3]] [1, 1]).map (·.2)) =
  some 200272118676933758514540309832435011
-- the bound covers the run in binary64
#guard (luErrUp Fmt.binary64 A3 b3).all fun (xs, e) =>
  maxDiff ((luProgram 3).2.toList.map fun i =>
    (slpFl (A3.flatten ++ b3 ++ [1]).toArray (luProgram 3).1).getD i 0) xs ≤ e
-- a zero pivot (no pivoting): no bound
#guard luErrUp Fmt.binary64 [[0, 1], [1, 0]] [1, 1] = none

-- L D Lᵀ factorization of a symmetric matrix and the three substitutions
/-- A symmetric 3 × 3 system. -/
def S3 : List (List ℚ) := [[4, 2, 1], [2, 5, 3], [1, 3, 6]]

#guard (ldltErrUp Fmt.binary64 S3 b3).map (·.1) = some [6 / 67, 7 / 67, 29 / 67]
#guard dec40 ((ldltErrUp Fmt.binary64 S3 b3).map (·.2)) = some 30121141591294230090820590
#guard dec40 ((ldltErrUp Fmt.binary32 [[1, 1 / 2], [1 / 2, 1 / 3]] [1, 1]).map (·.2)) =
  some 282527137689487394122577020155458009
#guard (ldltErrUp Fmt.binary64 S3 b3).all fun (xs, e) =>
  maxDiff ((ldltProgram 3).2.toList.map fun i =>
    (slpFl (S3.flatten ++ b3 ++ [1, 0, -1]).toArray (ldltProgram 3).1).getD i 0) xs ≤ e

-- Cholesky's method `L Lᵀ`, with square roots (`Englib.Core.Float.Cholesky`)
#guard (cholErrUp Fmt.binary64 S3 b3).map (·.1) = some [6 / 67, 7 / 67, 29 / 67]
#guard dec40 ((cholErrUp Fmt.binary64 [[4, 2], [2, 3]] [1, 1]).map (·.2)) =
  some 11938128395011665767204739
-- not positive definite: refused
#guard cholErrUp Fmt.binary64 [[1, 2], [2, 1]] [1, 1] = none
-- a run in binary64 where every square root is exact: `[[4, 2], [2, 5]] = L Lᵀ`, `L = [[2, 0],
-- [1, 2]]`, `b = (1, 1/10)`
/-- The run: `l₁₁ = √4`, `l₂₁ = 2 / l₁₁`, `l₂₂ = √(5 − l₂₁²)`, then the two substitutions. -/
def cholRun : List ℚ :=
  let l11 : ℚ := 2
  let l21 := fl (2 / l11)
  let l22 : ℚ := 2
  let y1 := fl (1 / l11)
  let y2 := fl (fl (fl (1 / 10) - fl (l21 * y1)) / l22)
  let x2 := fl (y2 / l22)
  let x1 := fl (fl (y1 - fl (l21 * x2)) / l11)
  [x1, x2]
#guard (cholErrUp Fmt.binary64 [[4, 2], [2, 5]] [1, 1 / 10]).all fun (xs, e) =>
  0 < maxDiff cholRun xs ∧ maxDiff cholRun xs ≤ e

-- error accumulated over the steps of a loop: `x' = 0.9 x + 0.1 u`, `|u| ≤ 1`
/-- A run of `x' = a x + b u` in `binary64` from `0`, inputs `us`: the states. -/
def filterFl (a b : ℚ) : List ℚ → ℚ → List ℚ
  | [], x => [x]
  | u :: us, x => x :: filterFl a b us (fl (fl (a * x) + fl (b * u)))

/-- The exact states of the same run. -/
def filterEx (a b : ℚ) : List ℚ → ℚ → List ℚ
  | [], x => [x]
  | u :: us, x => x :: filterEx a b us (a * x + b * u)

/-- Fifty inputs between `−1` and `1`. -/
def ins : List ℚ := (List.range 50).map fun k => fl (((k * 37 % 41 : ℕ) : ℚ) / 20 - 1)

#guard dec40 (recErrUp Fmt.binary64 [[9 / 10]] [[1 / 10]] [0] 1 (some 50) 0 0) =
  some 21528346462302360638715223
-- the bound covers the run (exact coefficients 9/10 and 1/10, as given)
#guard (recErrUp Fmt.binary64 [[9 / 10]] [[1 / 10]] [0] 1 (some 50) 0 0).all fun e =>
  maxDiff (filterFl (9 / 10) (1 / 10) ins 0) (filterEx (9 / 10) (1 / 10) ins 0) ≤ e
-- at every step: the bounds found by the Python producer, kept by one step
#guard (recErrUp Fmt.binary64 [[9 / 10]] [[1 / 10]] [0] 1 none
  (18446744090889461787 / 18446744073709551616)
  (5767422278172672325 / 2596148429267413814265248164610048)).isSome
-- a pure integrator has no bound for ever, but one over a horizon
#guard (recErrUp Fmt.binary64 [[1]] [[1 / 1000]] [0] 1 none 2 (1 / 1000)).isNone
#guard (recErrUp Fmt.binary64 [[1]] [[1 / 1000]] [0] 1 (some 1000) 0 0).isSome

-- a damped rotation contracts over several steps only (`Englib.Core.Float.Loop`)
/-- `0.99` times a rotation of about `0.1` radian. -/
def rotA : List (List ℚ) :=
  [[99 / 100 * (995 / 1000), -(99 / 100 * (998 / 10000))],
    [99 / 100 * (998 / 10000), 99 / 100 * (995 / 1000)]]
#guard (recErrUp Fmt.binary64 rotA [[1 / 100], [0]] [1, 0] 1 none 3 (1 / 1000)).isNone
#guard (loopErrUp Fmt.binary64 rotA [[1 / 100], [0]] [1, 0] 1 3 8).isNone
#guard dec40 (loopErrUp Fmt.binary64 rotA [[1 / 100], [0]] [1, 0] 1 3 16) =
  some 1638889010343474735383992402
-- the filter: the same bound as one-step contraction
#guard (loopErrUp Fmt.binary64 [[9 / 10]] [[1 / 10]] [0] 1 (102 / 100) 1).isSome
-- a state bound too small
#guard (loopErrUp Fmt.binary64 rotA [[1 / 100], [0]] [1, 0] 1 1 16).isNone

-- errors accumulated by any repeated computation (`Englib.Core.Accumulation`)
#guard Englib.Accumulation.accumUp (9 / 10) (1 / 1000000) 0 none = some (1 / 100000)
#guard Englib.Accumulation.accumUp 2 1 0 none = none
#guard Englib.Accumulation.accumUp 1 1 0 (some 5) = some 5
-- with `L = 2`, `δ = 1`: 1, 3, 7, 15, 31
#guard Englib.Accumulation.accumUp 2 1 0 (some 5) = some 31

/-! ### Formulas: the area of a needle-like triangle (Kahan) -/

/-- The sides of a needle-like triangle, as binary64 numbers. -/
def needle : List ℚ :=
  [100000, 3435973829584455 / 34359738368, 2674777890687885 / 9223372036854775808]

/-- Steps of a formula from `(op, args)` pairs. -/
def steps (l : List (EOp × List ℕ)) : List ENode := l.map fun p => ⟨p.1, p.2⟩

/-- Heron's formula `√(s (s − a) (s − b) (s − c))`, `s = (a + b + c) / 2`. -/
def heron : List ENode := steps [(.add, [0, 1]), (.add, [4, 2]), (.div, [5, 3]), (.sub, [6, 0]),
  (.sub, [6, 1]), (.sub, [6, 2]), (.mul, [6, 7]), (.mul, [10, 8]), (.mul, [11, 9]), (.sqrt, [12])]

/-- Kahan's arrangement `√((a + (b + c)) (c − (a − b)) (c + (a − b)) (a + (b − c))) / 4`. -/
def kahan : List ENode := steps [(.sub, [1, 2]), (.add, [0, 4]), (.sub, [0, 1]), (.add, [2, 6]),
  (.sub, [2, 6]), (.add, [1, 2]), (.add, [0, 9]), (.mul, [10, 8]), (.mul, [11, 7]),
  (.mul, [12, 5]), (.sqrt, [13]), (.div, [14, 3])]

-- the bounds agree with the Python producer to every digit
#guard dec40 (exprErrUp Fmt.binary64 (Binary.binary64.isExact false) (needle ++ [4]) kahan) =
  some 55532824769514071316397985
#guard dec40 (exprErrUp Fmt.binary64 (Binary.binary64.isExact false) (needle ++ [2]) heron) =
  some 32206313129444595826496106629928948
-- `a − b` is exact (Sterbenz), as the checker sees: rounding it in binary64 changes nothing
#guard Binary.binary64.isExact false (100000 - 3435973829584455 / 34359738368)
#guard Binary.binary64.roundRaw (100000 - 3435973829584455 / 34359738368) =
  100000 - 3435973829584455 / 34359738368
-- `0.1` is not a binary64 number; `0.5` is, and the subnormal `2^(−1074)` too unless flushed
#guard !Binary.binary64.isExact false (1 / 10)
#guard Binary.binary64.isExact false (1 / 2)
#guard Binary.binary64.isExact false (pow2 (-1074))
#guard !Binary.binary64.isExact true (pow2 (-1074))
-- a divisor that may be zero: no bound
#guard exprErrUp Fmt.binary64 (Binary.binary64.isExact false) [1, 0]
  (steps [(.div, [0, 1])]) = none
