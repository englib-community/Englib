/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Statistics.ShiftMonitor.Meaning

/-!
# Tests: the shift monitor

The ranks of the tree against a count over all pairs, the fairness of the rule against every
order of a few items, and `conformal-shift-monitor` certificates: each refusal and the example
files.
-/

namespace Englib.Tests.ShiftMonitor

open Englib.ShiftMonitor Englib.Cert

/-- A few hundred numbers in a scrambled order, all different. -/
def scrambled (n : Nat) : List Nat := (List.range n).map fun i => (i * 7919 + 13) % 10007

def below (a b : Nat) : Bool := decide (a < b)

/-- The rank of each item among the earlier ones, by the tree. -/
def treeRanks (l : List Nat) : List (Option Nat) :=
  (l.foldl (fun (T, out) x => (T.insert below x, T.rank? below x :: out))
    (RankTree.nil, [])).2.reverse

/-- The same, counting. -/
def naiveRanks (l : List Nat) : List (Option Nat) :=
  l.zipIdx.map fun (x, i) => some ((l.take i).countP (below · x))

def depth : RankTree Nat → Nat
  | .nil => 0
  | .node _ l _ r => max (depth l) (depth r) + 1

#guard treeRanks (scrambled 400) == naiveRanks (scrambled 400)
#guard treeRanks (List.range 300) == naiveRanks (List.range 300)
#guard treeRanks (List.range 300).reverse == naiveRanks (List.range 300).reverse
-- an item already there has no rank
#guard ((scrambled 50).foldl (·.insert below ·) RankTree.nil).rank? below 13 == none
-- the tree stays shallow on a sorted log: 4096 items in at most 2 · 12 levels
#guard depth ((List.range 4096).foldl (·.insert below ·) RankTree.nil) ≤ 24

/-- Every sequence of ranks of `n` items. -/
def rankSequences : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (rankSequences n).flatMap fun rs => (List.range (n + 1)).map fun r => rs ++ [r]

-- fair over all 720 orders of 6 items, and the rounding loses almost nothing
#guard (List.range 4).all fun reference =>
  let total := ((rankSequences 6).map (wealthAfter reference)).sum
  decide (total ≤ 720 * unit ∧ 720 * unit ≤ total + 10 ^ 6)
-- at every step, from every sequence of ranks
#guard (rankSequences 5).all fun rs =>
  decide (((List.range 6).map fun r => wealthAfter 2 (rs ++ [r])).sum ≤ 6 * wealthAfter 2 rs)
-- a bet that pays: the new item above 9 earlier ones, everything at stake
#guard RankBet.payout ⟨true, 4⟩ 10 9 1000 == 1900
#guard RankBet.payout ⟨false, 4⟩ 10 9 1000 == 100
#guard RankBet.payout ⟨true, 1⟩ 10 9 1000 == 1225
-- the reserve lasts: the fresh stakes of the first million items add up to less than it
#guard decide (((List.range 20).map fun k => 2 ^ k * bets.length * freshStake (2 ^ k)).sum < unit)

/-- A certificate from its fields after `rule`. -/
def json (rest : String) : String :=
  "{\"kind\":\"conformal-shift-monitor\",\"rule\":\"restarting-ranks-v1\"," ++ rest ++ "}"

def why (s : String) : String :=
  match verifyShiftMonitorJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1

/-- Rising scores: each new one is above all the earlier ones. -/
def rising (n : Nat) : String := "\"scores\":" ++ toString (List.range n)

#guard why (json (rising 5 ++ ",\"risk\":0.01")) == ""
#guard why (json "\"scores\":[],\"risk\":0.01") == ""
#guard mentions (json (rising 30 ++ ",\"risk\":0.01")) "alarm is due at scores["
#guard mentions (json (rising 5 ++ ",\"risk\":0.01,\"alarm\":4")) "no alarm is due"
#guard mentions (json (rising 5 ++ ",\"risk\":1")) "between 0 and 1"
#guard mentions (json (rising 5 ++ ",\"risk\":0")) "between 0 and 1"
#guard mentions (json (rising 5 ++ ",\"risk\":\"1/0\"")) "risk"
#guard mentions (json ("\"scores\":[1,\"1/0\"],\"risk\":0.01")) "scores[1]: zero"
#guard mentions (json (rising 5 ++ ",\"risk\":0.01,\"ties\":[1,2]")) "2 numbers for 5 items"
#guard mentions (json "\"reference\":[1,2],\"scores\":[3,2],\"risk\":0.01")
  "scores[1] equals reference[1]"
#guard why (json "\"reference\":[1,2],\"scores\":[3,2],\"ties\":[0,0,0,1],\"risk\":0.01") == ""
#guard mentions (json "\"reference\":[1,2],\"scores\":[3,2],\"ties\":[9,0,9,0],\"risk\":0.01")
  "scores[1] equals reference[1]"
#guard mentions ("{\"kind\":\"conformal-shift-monitor\",\"rule\":\"my-rule\",\"scores\":[1]," ++
  "\"risk\":0.01}") "not known"

/- The meaning, for any law of the items under which nothing changes. -/
example (V : VerifiedShiftMonitor) {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (S : Ω → ℕ → Item)
    (hS : ∀ i, Measurable fun ω => S ω i)
    (hind : ProbabilityTheory.iIndepFun (fun i ω => S ω i) μ)
    (hid : ∀ i, μ.map (fun ω => S ω i) = μ.map fun ω => S ω 0) :
    μ {ω | ∃ n, Alarm V.reference V.risk (fun i => (S ω i).key) n} ≤ ENNReal.ofReal V.risk :=
  V.false_alarm μ S hS (exchangeable_of_iIndepFun hS hind hid)

-- the example certificates
#eval show IO Unit from do
  let dir := "examples/certificates/"
  for (name, part) in [("valid_conformal_shift_monitor", ""),
      ("valid_conformal_shift_monitor_quiet", ""), ("valid_conformal_shift_monitor_ties", ""),
      ("invalid_conformal_shift_monitor_hidden", "says that there is none"),
      ("invalid_conformal_shift_monitor_late", "not at scores["),
      ("invalid_conformal_shift_monitor_false", "no alarm is due"),
      ("invalid_conformal_shift_monitor_no_ties", "has no rank")] do
    let s ← IO.FS.readFile (dir ++ name ++ ".json")
    unless (if part == "" then why s == "" else mentions s part) do
      throw (IO.userError s!"{name}: {why s}")

end Englib.Tests.ShiftMonitor
