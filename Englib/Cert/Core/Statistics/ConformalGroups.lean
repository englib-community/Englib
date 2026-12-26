/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Statistics.Conformal.Defs

/-!
# Conformal prediction by group, and an alarm for unusual inputs (JSON)

Two certificate kinds that calibrate each group of items apart. A group is a class, or an
operating region (day and night, each machine). Both hold, for every group, the scores of its
calibration items and a threshold, and the checker requires at least
`⌈(n + 1) (1 − α)⌉` of the `n` scores of the group at or below the threshold. A group with too
few items has no threshold.

A `conformal-groups` certificate gives prediction sets: the answers whose score is at most the
threshold. The claim: within each group, the set holds the true answer with probability at least
`1 − α`. With `"by": "class"`, group `y` holds the items whose true answer is `y`, and the answer
`y` is kept by the threshold of group `y`; with `"by": "region"` the group of an item is known
from its input.

```json
{ "kind": "conformal-groups", "by": "class", "risk": 0.25, "groups": [
    { "name": "bolt", "scores": [0.1, 0.4, 0.2], "threshold": 0.4 },
    { "name": "nut", "scores": [0.3, 0.6, 0.5], "threshold": 0.6 } ],
  "tests": [ { "scores": [0.3, 0.7], "label": 0, "set": [0] } ] }
```

A `conformal-alarm` certificate judges single inputs by a score that is large when the input is
unusual: an alarm is due when the score is above the threshold of its group. The claim: within
each group, an input like the calibration ones raises an alarm with probability at most `α`.

```json
{ "kind": "conformal-alarm", "risk": 0.25,
  "groups": [ { "scores": [0.1, 0.4, 0.2], "threshold": 0.4 } ],
  "inputs": [ { "score": 0.3 }, { "score": 0.7 } ], "alarms": [1] }
```

## Main definitions

* `Cert.CalibratedGroup`: a group with a threshold that its scores support.
* `Cert.ConformalGroupsLit`, `Cert.VerifiedConformalGroups`, `Cert.verifyConformalGroupsJson`.
* `Cert.ConformalAlarmLit`, `Cert.VerifiedConformalAlarm`, `Cert.verifyConformalAlarmJson`.

## Main statements

In `Englib.Cert.Core.Statistics.ConformalGroups.Meaning`:

* `Cert.CalibratedGroup.coverage`: **for exchangeable items, the coverage within the group is at
  least `1 − α`**; `Cert.CalibratedGroup.false_alarm`: an alarm within the group is false with
  probability at most `α`.
* `Cert.VerifiedConformalGroups.mem_set`, `Cert.VerifiedConformalAlarm.mem_alarms`: what the
  computed sets and alarms are.

## Implementation notes

One pass over the calibration scores of each group and one over the items to judge; no sorting
(the scores are sorted only to write the message of a refused certificate).

## Tags

certificate, JSON, conformal prediction, class-conditional, Mondrian, anomaly detection, false
alarm, machine learning
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One group of calibration items, as written. -/
structure CalibratedGroupLit where
  /-- A name for the group (optional). -/
  name : Option String := none
  /-- The scores of its calibration items. -/
  scores : Array RatLit
  /-- The threshold; left out when the group has too few items for one. -/
  threshold : Option RatLit := none
  /-- The risk of this group, when it is not the one of the certificate. -/
  risk : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- A group of calibration items with a threshold that its scores support, or none. -/
structure CalibratedGroup where
  /-- The name, or the position of the group. -/
  name : String
  /-- The scores of its calibration items. -/
  scores : List Rat
  /-- The risk `α`. -/
  risk : Rat
  /-- The threshold, if any. -/
  threshold : Option Rat
  /-- **Proof**: `0 < α < 1`. -/
  risk_mem : 0 < risk ∧ risk < 1
  /-- **Proof**: at least `⌈(n + 1) (1 − α)⌉` scores are at or below the threshold. -/
  enough : ∀ t, threshold = some t →
    Statistics.conformalRank scores.length risk ≤ Statistics.countLe scores t

/-- Whether a score is at most a threshold; without a threshold every score is. -/
def allowed (threshold : Option Rat) (x : Rat) : Bool :=
  match threshold with
  | some t => decide (x ≤ t)
  | none => true

/-- Read and check one group. -/
def parseCalibratedGroup (risk : RatLit) (i : Nat) (g : CalibratedGroupLit) :
    Except String CalibratedGroup := do
  let name := g.name.getD (toString i)
  let r := g.risk.getD risk
  if r.den == 0 then throw s!"groups[{i}].risk: zero denominator"
  if let some k := g.scores.findIdx? (·.den == 0) then
    throw s!"groups[{i}].scores[{k}]: zero denominator"
  if g.threshold.any (·.den == 0) then throw s!"groups[{i}].threshold: zero denominator"
  let scores := g.scores.toList.map RatLit.toRat
  let α := r.toRat
  let n := scores.length
  let k := Statistics.conformalRank n α
  if hr : 0 < α ∧ α < 1 then
    match g.threshold.map RatLit.toRat with
    | none => pure ⟨name, scores, α, none, hr, fun _ h => nomatch h⟩
    | some t =>
      if he : k ≤ Statistics.countLe scores t then
        pure ⟨name, scores, α, some t, hr, fun _ h => by cases h; exact he⟩
      else if n < k then
        throw s!"groups[{i}].threshold: the {n} calibration items of group {name} are too few \
          for a risk of {showShort α} (the rank ⌈({n} + 1) (1 − {showShort α})⌉ is {k}): \
          leave the threshold out, give more items or a larger risk"
      else
        let least := (scores.mergeSort fun a b => decide (a ≤ b)).getD (k - 1) 0
        throw s!"groups[{i}].threshold: only {Statistics.countLe scores t} of the {n} scores of \
          group {name} are at most {showShort t}, fewer than the rank {k} = \
          ⌈({n} + 1) (1 − {showShort α})⌉: the threshold must be at least {exactText least}"
  else throw s!"groups[{i}]: the risk {showShort α} must be between 0 and 1"

/-- Read the groups: at least one. -/
def parseCalibratedGroups (risk : RatLit) (gs : Array CalibratedGroupLit) :
    Except String (Array CalibratedGroup) := do
  if gs.isEmpty then throw "groups: give at least one group"
  gs.mapIdxM fun i g => parseCalibratedGroup risk i g

/-! ### Prediction sets by group -/

/-- One item whose prediction set the checker computes. -/
structure GroupTestLit where
  /-- The score of each answer (position in the array, from 0). -/
  scores : Array RatLit
  /-- The group of the item (position in `groups`), when the groups are regions. -/
  group : Option Nat := none
  /-- The true answer, when known. -/
  label : Option Nat := none
  /-- The claimed prediction set, in increasing order. -/
  set : Option (Array Nat) := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `conformal-groups` certificate. -/
structure ConformalGroupsLit where
  /-- Must be `"conformal-groups"`. -/
  kind : String
  /-- What a group is: `"class"` (the true answer) or `"region"` (known from the input). -/
  «by» : String
  /-- The risk `α` of each group that gives none of its own. -/
  risk : RatLit
  /-- The groups; with `"by": "class"`, group `y` is that of the answer `y`. -/
  groups : Array CalibratedGroupLit
  /-- Items whose prediction sets the checker computes. -/
  tests : Option (Array GroupTestLit) := none
  deriving FromJson, ToJson, Repr

/-- An item to predict: the scores of its answers, its region (0 when the groups are classes) and
its true answer, when known. -/
structure GroupTest where
  /-- The score of each answer. -/
  scores : List Rat
  /-- The region. -/
  group : Nat
  /-- The true answer. -/
  label : Option Nat

/-- A verified `conformal-groups` certificate. -/
structure VerifiedConformalGroups where
  /-- Whether the groups are the classes, not regions. -/
  byClass : Bool
  /-- The groups, each with a threshold that its scores support. -/
  groups : Array CalibratedGroup
  /-- The items to predict. -/
  tests : List GroupTest

namespace VerifiedConformalGroups

/-- The threshold that the answer `y` of an item must meet: that of the group of class `y`, or of
the item's region. -/
def threshold (V : VerifiedConformalGroups) (t : GroupTest) (y : Nat) : Option Rat :=
  V.groups[if V.byClass then y else t.group]?.bind (·.threshold)

/-- The prediction set of an item: the answers with an allowed score, in increasing order. -/
def set (V : VerifiedConformalGroups) (t : GroupTest) : List Nat :=
  (t.scores.zipIdx.filter fun p => allowed (V.threshold t p.2) p.1).map (·.2)

end VerifiedConformalGroups

/-- Validate a raw `conformal-groups` certificate. -/
def verifyConformalGroups (c : ConformalGroupsLit) : Except String VerifiedConformalGroups := do
  unless c.kind = "conformal-groups" do
    throw s!"kind: expected \"conformal-groups\", got \"{c.kind}\""
  let byClass ← match c.by with
    | "class" => pure true
    | "region" => pure false
    | b => throw s!"by: expected \"class\" or \"region\", got \"{b}\""
  let groups ← parseCalibratedGroups c.risk c.groups
  let tests ← (c.tests.getD #[]).toList.zipIdx.mapM fun (t, i) => do
    if t.scores.any (·.den == 0) then throw s!"tests[{i}].scores: zero denominator"
    let n := t.scores.size
    if byClass then
      unless n = groups.size do
        throw s!"tests[{i}].scores: {n} scores for {groups.size} classes"
      if t.group.isSome then throw s!"tests[{i}].group: the groups are classes, not regions"
    else
      match t.group with
      | none => throw s!"tests[{i}].group: give the region of the item"
      | some g => unless g < groups.size do
          throw s!"tests[{i}].group: {g}, but there are {groups.size} groups"
    if let some y := t.label then
      unless y < n do throw s!"tests[{i}].label: {y}, but the item has {n} scores"
    pure (GroupTest.mk (t.scores.toList.map RatLit.toRat) (t.group.getD 0) t.label, t.set)
  let V : VerifiedConformalGroups := ⟨byClass, groups, tests.map (·.1)⟩
  for ((t, claimed), i) in tests.zipIdx do
    if let some s := claimed then
      unless s.toList == V.set t do
        throw s!"tests[{i}].set: the answers with an allowed score are {V.set t}, not {s.toList}"
  pure V

/-- `verifyConformalGroups` of a certificate's JSON value. -/
def verifyConformalGroupsOfJson (j : Json) : Except String VerifiedConformalGroups := do
  let c ← fromJson? (α := ConformalGroupsLit) j
  verifyConformalGroups c

/-- Parse a JSON string and `verifyConformalGroups` it. -/
def verifyConformalGroupsJson (s : String) : Except String VerifiedConformalGroups := do
  let j ← Json.parse s
  verifyConformalGroupsOfJson j

/-! ### Alarms for unusual inputs -/

/-- One input to judge. -/
structure AlarmInputLit where
  /-- Its score, large when the input is unusual. -/
  score : RatLit
  /-- Its group (position in `groups`); may be left out when there is one group. -/
  group : Option Nat := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `conformal-alarm` certificate. -/
structure ConformalAlarmLit where
  /-- Must be `"conformal-alarm"`. -/
  kind : String
  /-- The risk `α` of each group that gives none of its own: the rate of false alarms. -/
  risk : RatLit
  /-- The groups of calibration items. -/
  groups : Array CalibratedGroupLit
  /-- The inputs to judge. -/
  inputs : Option (Array AlarmInputLit) := none
  /-- The claimed positions, in `inputs`, of those that raise an alarm, in increasing order. -/
  alarms : Option (Array Nat) := none
  deriving FromJson, ToJson, Repr

/-- A verified `conformal-alarm` certificate. -/
structure VerifiedConformalAlarm where
  /-- The groups, each with a threshold that its scores support. -/
  groups : Array CalibratedGroup
  /-- The inputs: score and group. -/
  inputs : List (Rat × Nat)

/-- The positions of the inputs that raise an alarm: a score above the threshold of the input's
group. A group without a threshold raises none. -/
def VerifiedConformalAlarm.alarms (V : VerifiedConformalAlarm) : List Nat :=
  (V.inputs.zipIdx.filter fun p =>
    !allowed (V.groups[p.1.2]?.bind (·.threshold)) p.1.1).map (·.2)

/-- Validate a raw `conformal-alarm` certificate. -/
def verifyConformalAlarm (c : ConformalAlarmLit) : Except String VerifiedConformalAlarm := do
  unless c.kind = "conformal-alarm" do
    throw s!"kind: expected \"conformal-alarm\", got \"{c.kind}\""
  let groups ← parseCalibratedGroups c.risk c.groups
  let inputs ← (c.inputs.getD #[]).toList.zipIdx.mapM fun (x, i) => do
    if x.score.den == 0 then throw s!"inputs[{i}].score: zero denominator"
    let g ← match x.group with
      | some g => pure g
      | none =>
        if groups.size = 1 then pure 0 else throw s!"inputs[{i}].group: give the group of the input"
    unless g < groups.size do
      throw s!"inputs[{i}].group: {g}, but there are {groups.size} groups"
    pure (x.score.toRat, g)
  let V : VerifiedConformalAlarm := ⟨groups, inputs⟩
  if let some claimed := c.alarms then
    let due := V.alarms
    unless claimed.toList == due do
      match due.find? (!claimed.contains ·), claimed.find? (!due.contains ·) with
      | some i, _ => throw s!"alarms: inputs[{i}] scores above the threshold of its group, and \
          is not listed"
      | none, some i => throw s!"alarms: {i} is listed, but no such input scores above the \
          threshold of its group"
      | none, none => throw "alarms: list each position once, in increasing order"
  pure V

/-- `verifyConformalAlarm` of a certificate's JSON value. -/
def verifyConformalAlarmOfJson (j : Json) : Except String VerifiedConformalAlarm := do
  let c ← fromJson? (α := ConformalAlarmLit) j
  verifyConformalAlarm c

/-- Parse a JSON string and `verifyConformalAlarm` it. -/
def verifyConformalAlarmJson (s : String) : Except String VerifiedConformalAlarm := do
  let j ← Json.parse s
  verifyConformalAlarmOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsConformalGroups

open Englib.Run Englib.Cert

/-- The groups in words, briefly: how many, their sizes, and those without a threshold. -/
def groupsText (gs : Array CalibratedGroup) : String :=
  let sizes := gs.toList.map (·.scores.length)
  let least := sizes.foldl min (sizes.headD 0)
  let bare := (gs.toList.filter (·.threshold.isNone)).map (·.name)
  let shown := ", ".intercalate (bare.take perStateShown)
  let more := if bare.length ≤ perStateShown then "" else ", …"
  s!"{gs.size} group{if gs.size = 1 then "" else "s"} of {least} or more calibration items" ++
    (if bare.isEmpty then "" else s!"; no threshold for {shown}{more}")

/-- The largest risk of the groups. -/
def largestRisk (gs : Array CalibratedGroup) : Rat := gs.foldl (fun r g => max r g.risk) 0

/-- Checks `conformal-groups` certificates. -/
def checkConformalGroups : KindCheck := .json fun j => do
  let V ← verifyConformalGroupsOfJson j
  let labelled := V.tests.filterMap fun t => t.label.map fun y => (V.set t).contains y
  let tests := if V.tests.isEmpty then "" else
    s!"; {V.tests.length} prediction sets computed" ++ (if labelled.isEmpty then "" else
      s!", {labelled.count true} of {labelled.length} true answers in their set")
  let what := if V.byClass then "each class" else "each region"
  pure ("covered",
    s!"  (coverage at least {showShort (1 - largestRisk V.groups)} within {what}: \
      {groupsText V.groups}{tests}; ",
    ["the calibration items and the items met in use, each with its group, are exchangeable (as \
        independent draws from one population are), and the calibration items were not used to \
        fit the model",
      "every calibration item is in its true group, and none was left out",
      "each threshold comes from a rule fixed before the calibration scores were seen, which \
        never goes below the score of the conformal rank of its group",
      "the coverage is on average over calibration sets and new items of the group, not for \
        each input"])

/-- Checks `conformal-alarm` certificates. -/
def checkConformalAlarm : KindCheck := .json fun j => do
  let V ← verifyConformalAlarmOfJson j
  let due := V.alarms
  let shown := ", ".intercalate ((due.take perStateShown).map toString)
  let what := if V.inputs.isEmpty then "" else
    s!"{due.length} alarm{if due.length = 1 then "" else "s"} in {V.inputs.length} inputs" ++
      (if due.isEmpty then "" else
        s!" (positions {shown}{if due.length ≤ perStateShown then "" else ", …"})") ++ "; "
  pure ("rate bounded",
    s!"  ({what}an input like the calibration ones raises an alarm with probability at most \
      {showShort (largestRisk V.groups)}, within {groupsText V.groups}; ",
    ["inputs that are not unusual are exchangeable with the calibration inputs of their group \
        (as independent draws from one population are)",
      "the calibration inputs were not used to fit the model or the score",
      "each threshold comes from a rule fixed before the calibration scores were seen, which \
        never goes below the score of the conformal rank of its group",
      "the rate is per input and on average over calibration sets: among many inputs some \
        false alarms are expected",
      "no alarm is not evidence that the input is usual: nothing is proved about missed ones"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "conformal-groups", check := checkConformalGroups,
    help := "  kind = conformal-groups: prediction sets that hold the true answer at a proved\n" ++
      "    rate within each class or operating region\n" },
  { kind := "conformal-alarm", check := checkConformalAlarm,
    help := "  kind = conformal-alarm: an alarm for unusual inputs with a proved rate of false\n" ++
      "    alarms per input, within each group\n" }]

end Englib.Cert.Kinds.CoreStatisticsConformalGroups
