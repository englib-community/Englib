/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Statistics.Conformal.Defs
import Englib.Cert.Core.Statistics.Conformal

/-!
# Tests: error rate bounds and conformal coverage

The rank `⌈(n + 1) (1 − α)⌉` against values computed by hand, the counts with ties, the
prediction sets, then `error-rate-bound` and `conformal-coverage` certificates: accepted ones,
each refusal, and the example files.
-/

open Englib.Statistics Englib.Cert

-- the rank: 40 · 0.9 = 36 exactly; 20 · 0.9 = 18; 10 · 0.95 = 9.5, so 10; 9 · 0.9 = 8.1, so 9
#guard conformalRank 39 (1 / 10) == 36
#guard conformalRank 19 (1 / 10) == 18
#guard conformalRank 9 (1 / 20) == 10
#guard conformalRank 8 (1 / 10) == 9
#guard conformalRank 0 (1 / 2) == 1
-- a risk of 1 or more gives no rank
#guard conformalRank 5 1 == 0
#guard conformalRank 5 2 == 0

-- counts, with ties
#guard countLe [1, 2, 2, 3] 2 == 3
#guard countLt [1, 2, 2, 3] 2 == 1
#guard countLe [] 2 == 0
#guard countLe [1 / 3, 1 / 2] (1 / 3) == 1

-- the counting statement on a list with ties, for every rank up to the length:
-- at least `k` entries have fewer than `k` entries strictly below them
#guard (List.range 8).all fun k =>
  let l : List Rat := [3, 1, 2, 2, 5, 2, 1]
  k ≤ l.countP fun x => decide (countLt l x < k)

-- prediction sets and error counts
#guard predictionSet [1 / 2, 3 / 5, 9 / 10] (3 / 5) == [0, 1]
#guard predictionSet [1 / 2, 3 / 5, 9 / 10] (1 / 10) == []
#guard predictionSet [9 / 10, 1 / 10, 9 / 10, 1 / 10] (1 / 2) == [1, 3]
#guard errorCount [0, 1, 0, 1, 1] == 3
#guard errorCount [] == 0

/-! ### `error-rate-bound` -/

/-- An `error-rate-bound` certificate from its fields after `kind`. -/
def erJson (rest : String) : String := "{\"kind\":\"error-rate-bound\"," ++ rest ++ "}"

-- 59 items without an error show 5% at 95%; 58 do not
#guard (verifyErrorRateBoundJson
  (erJson "\"items\":59,\"errors\":0,\"bound\":0.05,\"risk\":0.05")).toOption.isSome
#guard (verifyErrorRateBoundJson
  (erJson "\"items\":58,\"errors\":0,\"bound\":0.05,\"risk\":0.05")).toOption.isNone
-- outcomes counted by the checker: 1 error in 10 items; 0.4^10 + 10 · 0.6 · 0.4^9 = 0.0017
#guard ((verifyErrorRateBoundJson
  (erJson "\"outcomes\":[0,0,1,0,0,0,0,0,0,0],\"bound\":0.6,\"risk\":0.05")).toOption.map
  fun V => (V.data.items, V.data.errors)) == some (10, 1)
-- counts given with the outcomes must agree with them
#guard (verifyErrorRateBoundJson (erJson
  "\"outcomes\":[0,0,1,0,0,0,0,0,0,0],\"items\":10,\"errors\":1,\"bound\":0.6,\"risk\":0.05")
  ).toOption.isSome
#guard (verifyErrorRateBoundJson (erJson
  "\"outcomes\":[0,0,1,0,0,0,0,0,0,0],\"items\":10,\"errors\":0,\"bound\":0.6,\"risk\":0.05")
  ).toOption.isNone
#guard (verifyErrorRateBoundJson (erJson
  "\"outcomes\":[0,0,1,0,0,0,0,0,0,0],\"items\":11,\"bound\":0.6,\"risk\":0.05")
  ).toOption.isNone
-- an outcome is 0 or 1
#guard (verifyErrorRateBoundJson
  (erJson "\"outcomes\":[0,2,0,0,0,0,0,0,0,0],\"bound\":0.6,\"risk\":0.05")).toOption.isNone
-- neither outcomes nor both counts; more errors than items; a risk or a bound out of range
#guard (verifyErrorRateBoundJson (erJson "\"items\":59,\"bound\":0.05,\"risk\":0.05")
  ).toOption.isNone
#guard (verifyErrorRateBoundJson
  (erJson "\"items\":5,\"errors\":6,\"bound\":1,\"risk\":0.05")).toOption.isNone
#guard (verifyErrorRateBoundJson
  (erJson "\"items\":59,\"errors\":0,\"bound\":0.05,\"risk\":1")).toOption.isNone
#guard (verifyErrorRateBoundJson
  (erJson "\"items\":59,\"errors\":0,\"bound\":1.5,\"risk\":0.05")).toOption.isNone
#guard (verifyErrorRateBoundJson
  (erJson "\"items\":59,\"errors\":0,\"bound\":\"1/0\",\"risk\":0.05")).toOption.isNone

/-! ### `conformal-coverage` -/

/-- A `conformal-coverage` certificate from its fields after `kind`. -/
def ccJson (rest : String) : String := "{\"kind\":\"conformal-coverage\"," ++ rest ++ "}"

/-- Nine calibration scores with ties; with a risk of 0.2 the rank is `⌈10 · 0.8⌉ = 8`, and the
score of rank 8 is `0.7`. -/
def nine : String := "\"scores\":[0.5,0.1,0.7,0.2,0.2,0.9,0.3,0.7,0.4],\"risk\":0.2,"

-- the score of rank 8, a larger threshold, and the score of rank 7 (tied with rank 8: valid)
#guard ((verifyConformalCoverageJson (ccJson (nine ++ "\"threshold\":0.7"))).toOption.map
  fun V => (V.data.rank, V.data.exact)) == some (8, true)
#guard ((verifyConformalCoverageJson (ccJson (nine ++ "\"threshold\":0.75"))).toOption.map
  fun V => (V.data.rank, V.data.exact)) == some (8, false)
-- just below the score of rank 8: only 6 scores at or below
#guard (verifyConformalCoverageJson (ccJson (nine ++ "\"threshold\":0.69"))).toOption.isNone
#guard scoreOfRank [1 / 2, 1 / 10, 7 / 10, 1 / 5, 1 / 5, 9 / 10, 3 / 10, 7 / 10, 2 / 5] 8
  == 7 / 10
-- too few calibration scores for the coverage: 9 scores, risk 0.05, rank 10
#guard (verifyConformalCoverageJson (ccJson
  "\"scores\":[0.5,0.1,0.7,0.2,0.2,0.9,0.3,0.7,0.4],\"risk\":0.05,\"threshold\":2")
  ).toOption.isNone
-- no calibration score; a risk out of range; a zero denominator
#guard (verifyConformalCoverageJson (ccJson "\"scores\":[],\"risk\":0.5,\"threshold\":2")
  ).toOption.isNone
#guard (verifyConformalCoverageJson (ccJson "\"scores\":[1,2,3],\"risk\":0,\"threshold\":3")
  ).toOption.isNone
#guard (verifyConformalCoverageJson (ccJson "\"scores\":[1,2,3],\"risk\":1,\"threshold\":3")
  ).toOption.isNone
#guard (verifyConformalCoverageJson
  (ccJson "\"scores\":[1,\"2/0\",3],\"risk\":0.5,\"threshold\":3")).toOption.isNone
-- test items: sets recomputed, true labels counted
#guard ((verifyConformalCoverageJson (ccJson (nine ++ "\"threshold\":0.7,\"tests\":[" ++
  "{\"scores\":[0.1,0.95,0.95],\"label\":0,\"set\":[0]}," ++
  "{\"scores\":[0.6,0.7,0.8],\"label\":2}," ++
  "{\"scores\":[0.71,0.72,0.73]}]"))).toOption.map
  fun V => (V.data.sets, V.data.labelled, V.data.covered)) ==
  some ([[0], [0, 1], []], 2, 1)
-- a claimed set that is not the computed one; a label that is not a position
#guard (verifyConformalCoverageJson (ccJson (nine ++ "\"threshold\":0.7,\"tests\":[" ++
  "{\"scores\":[0.6,0.7,0.8],\"set\":[0]}]"))).toOption.isNone
#guard (verifyConformalCoverageJson (ccJson (nine ++ "\"threshold\":0.7,\"tests\":[" ++
  "{\"scores\":[0.6,0.7,0.8],\"label\":3}]"))).toOption.isNone

-- the example certificates
#eval show IO Unit from do
  let dir := "examples/certificates/"
  let must (name : String) (ok : Bool) (run : String → Except String Unit) : IO Unit := do
    let s ← IO.FS.readFile (dir ++ name)
    match run s, ok with
    | .ok _, false => throw (IO.userError s!"{name}: accepted")
    | .error e, true => throw (IO.userError s!"{name}: refused: {e}")
    | _, _ => pure ()
  let er (s : String) : Except String Unit := do
    let V ← verifyErrorRateBoundJson s
    unless V.data.items == 400 || V.data.items == 1000 do throw "unexpected number of items"
  let cc (s : String) : Except String Unit := do
    let V ← verifyConformalCoverageJson s
    unless V.data.rank == 36 do throw "unexpected rank"
    unless V.data.tests.isEmpty || (V.data.labelled, V.data.covered) == (4, 3) do
      throw "unexpected coverage of the test items"
  must "valid_error_rate_bound.json" true er
  must "valid_error_rate_bound_no_error.json" true er
  must "invalid_error_rate_bound_below.json" false er
  must "invalid_error_rate_bound_miscount.json" false er
  must "valid_conformal_coverage.json" true cc
  must "valid_conformal_coverage_rounded.json" true cc
  must "invalid_conformal_coverage_low.json" false cc
  must "invalid_conformal_coverage_few.json" false cc
  must "invalid_conformal_coverage_wrong_set.json" false cc
