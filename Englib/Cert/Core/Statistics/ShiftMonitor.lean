/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Statistics.ShiftMonitor.Defs

/-!
# Shift monitor of a model in service (JSON)

A `conformal-shift-monitor` certificate: the scores of a model on reference items (when it was
known to work) and then, in the order they came, on the items met in service; a false-alarm rate
`risk`; and the position of the item at which the alarm is due, or no position for "no alarm".

```json
{ "kind": "conformal-shift-monitor", "rule": "restarting-ranks-v1",
  "reference": [0.2, 0.5, 0.1], "scores": [0.4, 0.3, 0.6], "risk": 0.01 }
```

The certificate gives no bets: a bet is worth something only if it was fixed before the score
was seen, and a file cannot show that. The betting rule has a name, and the checker computes
every rank, every bet and the wealth itself (`ShiftMonitor.run`), then compares the alarm. The
claim: this log gives this alarm (or none) under the rule, and the rule raises a false alarm,
ever, with probability at most `risk`.

`ties` gives one whole number per item, the reference ones first, that orders items with equal
scores. It is needed only when two scores are equal, and must then be drawn at random.

## Main definitions

* `Cert.ShiftMonitorLit`, `Cert.VerifiedShiftMonitor`, `Cert.verifyShiftMonitorJson`.

## Main statements

In `Englib.Cert.Core.Statistics.ShiftMonitor.Meaning`:

* `Cert.VerifiedShiftMonitor.due`, `Cert.VerifiedShiftMonitor.not_due`: the alarm is due at the
  given item and at none before it; or at no item of the log.
* `Cert.VerifiedShiftMonitor.false_alarm`: **for exchangeable items, the probability that the
  rule ever raises an alarm is at most `risk`**.

## Implementation notes

The ranks come from a balanced tree (`Core.RankTree`), so the cost is near-linear in the length
of the log. The money is held in whole units of `2⁻¹⁰⁰`, rounded down.

## Tags

certificate, JSON, distribution shift, drift, monitoring, conformal test martingale, false
alarm, machine learning
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- The name of the betting rule of `ShiftMonitor.Defs`. A released rule never changes: another
rule gets another name. -/
def shiftMonitorRule : String := "restarting-ranks-v1"

/-- Raw (untrusted) `conformal-shift-monitor` certificate. -/
structure ShiftMonitorLit where
  /-- Must be `"conformal-shift-monitor"`. -/
  kind : String
  /-- The betting rule, by name: `"restarting-ranks-v1"`. -/
  rule : String
  /-- The scores of the reference items, in order (none by default). They are ranked, not bet
  on. -/
  reference : Option (Array RatLit) := none
  /-- The scores of the monitored items, in the order they came. -/
  scores : Array RatLit
  /-- One number for each item, the reference ones first, that orders equal scores. -/
  ties : Option (Array Nat) := none
  /-- The false-alarm rate, between 0 and 1: the alarm is raised at a wealth of `1 / risk`. -/
  risk : RatLit
  /-- The position in `scores`, from 0, of the item at which the alarm is due; none when the
  log ends without an alarm. -/
  alarm : Option Nat := none
  deriving FromJson, ToJson, Repr

/-- The outcome that the certificate claims: an alarm at the item of position `p` among the
monitored ones, or a log that ends without an alarm. -/
def ShiftMonitorClaim (reference : Nat) (alarm : Option Nat) (final : ShiftMonitor.State) :
    ShiftMonitor.Outcome → Prop
  | .alarm m => m = final ∧ alarm.map (fun p => reference + p + 1) = some m.items
  | .quiet m => m = final ∧ alarm = none
  | .tie _ => False

/-- A verified `conformal-shift-monitor` certificate. -/
structure VerifiedShiftMonitor where
  /-- The items: the reference ones, then the monitored ones, in order. -/
  log : List ShiftMonitor.Item
  /-- How many of them are reference items. -/
  reference : Nat
  /-- The false-alarm rate. -/
  risk : Rat
  /-- The position of the alarm among the monitored items, from 0; `none` for no alarm. -/
  alarm : Option Nat
  /-- The state of the monitor at the alarm, or at the end of the log. -/
  final : ShiftMonitor.State
  /-- **Proof**: `0 < risk < 1`. -/
  risk_mem : 0 < risk ∧ risk < 1
  /-- **Proof**: the rule, run on the log, gives the claimed outcome. -/
  outcome : ShiftMonitorClaim reference alarm final
    (ShiftMonitor.run reference (ShiftMonitor.alarmLevel risk) log)

/-- The wealth of a state, as a number: the starting wealth is 1. -/
def wealthRat (m : ShiftMonitor.State) : Rat := (m.wealth : Rat) / (ShiftMonitor.unit : Rat)

/-- An item in words: its position in the reference or among the monitored scores. -/
def itemText (reference i : Nat) : String :=
  if i < reference then s!"reference[{i}]" else s!"scores[{i - reference}]"

/-- Validate a raw `conformal-shift-monitor` certificate. -/
def verifyShiftMonitor (c : ShiftMonitorLit) : Except String VerifiedShiftMonitor := do
  unless c.kind = "conformal-shift-monitor" do
    throw s!"kind: expected \"conformal-shift-monitor\", got \"{c.kind}\""
  unless c.rule = shiftMonitorRule do
    throw s!"rule: \"{c.rule}\" is not known; the rule is \"{shiftMonitorRule}\""
  checkVector "risk" #[c.risk] 1
  let ref := c.reference.getD #[]
  if let some i := ref.findIdx? (·.den == 0) then throw s!"reference[{i}]: zero denominator"
  if let some i := c.scores.findIdx? (·.den == 0) then throw s!"scores[{i}]: zero denominator"
  let n := ref.size + c.scores.size
  if let some t := c.ties then
    unless t.size = n do
      throw s!"ties: {t.size} numbers for {n} items (the reference ones first, then the scores)"
  let values := (ref ++ c.scores).toList.map RatLit.toRat
  let log := match c.ties with
    | some t => values.zip t.toList
    | none => values.map fun s => (s, 0)
  let risk := c.risk.toRat
  if hr : 0 < risk ∧ risk < 1 then
    match h : ShiftMonitor.run ref.size (ShiftMonitor.alarmLevel risk) log with
    | .tie k =>
      let x := log.getD k (0, 0)
      let i := log.findIdx (· == x)
      throw s!"ties: {itemText ref.size k} equals {itemText ref.size i}, so it has no rank: \
        give in ties a number for each item, drawn at random when the item came (equal scores \
        are ordered by it)"
    | .alarm m =>
      if ha : c.alarm.map (fun p => ref.size + p + 1) = some m.items then
        pure ⟨log, ref.size, risk, c.alarm, m, hr, by rw [h]; exact ⟨rfl, ha⟩⟩
      else
        let due := m.items - ref.size - 1
        match c.alarm with
        | none => throw s!"alarm: the alarm is due at scores[{due}], where the wealth reaches \
            {showShort (wealthRat m)}, and the certificate says that there is none"
        | some p => throw s!"alarm: the alarm is due at scores[{due}], not at scores[{p}]"
    | .quiet m =>
      if ha : c.alarm = none then
        pure ⟨log, ref.size, risk, c.alarm, m, hr, by rw [h]; exact ⟨rfl, ha⟩⟩
      else throw s!"alarm: no alarm is due in this log (the wealth never reaches \
        {showShort (1 / risk)}; at the end it is {showShort (wealthRat m)})"
  else throw s!"risk: {showShort risk} must be between 0 and 1"

/-- `verifyShiftMonitor` of a certificate's JSON value. -/
def verifyShiftMonitorOfJson (j : Json) : Except String VerifiedShiftMonitor := do
  let c ← fromJson? (α := ShiftMonitorLit) j
  verifyShiftMonitor c

/-- Parse a JSON string and `verifyShiftMonitor` it. -/
def verifyShiftMonitorJson (s : String) : Except String VerifiedShiftMonitor := do
  let j ← Json.parse s
  verifyShiftMonitorOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsShiftMonitor

open Englib.Run Englib.Cert

/-- Checks `conformal-shift-monitor` certificates. -/
def checkShiftMonitor : KindCheck := .json fun j => do
  let V ← verifyShiftMonitorOfJson j
  let monitored := V.log.length - V.reference
  let (verdict, what) := match V.alarm with
    | some p => ("ALARM", s!"the alarm is due at scores[{p}], after {p + 1} monitored items, \
        with a wealth of {showShort (wealthRat V.final)}")
    | none => ("no alarm", s!"no alarm is due in {monitored} monitored items; the wealth at the \
        end is {showShort (wealthRat V.final)}")
  pure (verdict,
    s!"  ({what}, for an alarm at {showShort (1 / V.risk)}; if nothing has changed, the rule \
      {shiftMonitorRule} ever raises an alarm with probability at most {showShort V.risk}; ",
    ["without a change the items, reference and monitored, are exchangeable (as independent \
        draws from one population are; a slow daily cycle, repeated items or items that come \
        in batches are not)",
      "the log is complete and in the order the items came: no item left out, added or moved, \
        and no fresh start after a high wealth",
      "the risk, the score and the number of reference items were chosen before the log was \
        seen, and one monitor is read (several monitors share the risk)",
      "the numbers in ties, if any, were drawn at random, independently of the items",
      "no alarm is not evidence that nothing changed: the rule looks for scores that rank \
        higher or lower than before, and may need many items"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "conformal-shift-monitor", check := checkShiftMonitor,
    help := "  kind = conformal-shift-monitor: from the scores of a model in service, whether\n" ++
      "    an alarm for a change is due, at a bounded probability of ever being false\n" }]

end Englib.Cert.Kinds.CoreStatisticsShiftMonitor
