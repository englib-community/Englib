/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Signal.Temporal.Defs

/-!
# Certificates: requirements with times on recorded signals (`signal-requirement`)

Parses a record of signals (sample times and values) and a requirement in signal temporal logic
(`Englib.Core.Signal.Temporal`), and decides it with exact fractions. Without a rate limit the
verdict is about the samples only; with one for every signal it is about every signal through the
samples that changes no faster than that. A requirement that is neither shown to hold nor shown
to be violated is refused.

## Main definitions

* `Cert.SignalRequirementLit`: the raw, untrusted schema.
* `Cert.VerifiedSignalRequirement`: the parsed record and requirement with the evaluation's answer.
* `Cert.verifySignalRequirement`, `Cert.verifySignalRequirementJson`.

## Main statements

* `Cert.VerifiedSignalRequirement.holds_samples`, `.fails_samples`, `.holds_between`,
  `.fails_between` (in `Requirement/Meaning`).

## Tags

certificate, signal temporal logic, requirement, test log, monitoring
-/

@[expose] public section

open Englib.Run Englib.Temporal

namespace Englib.Cert

/-- One recorded signal. -/
structure TemporalSignalLit where
  /-- Its name, used by the requirement. -/
  name : String
  /-- Its value at each sample time. -/
  values : Array RatLit
  /-- The most it changes per unit of time, between samples too. -/
  rate : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure SignalRequirementLit where
  /-- Must be `"signal-requirement"`. -/
  kind : String
  /-- The sample times, increasing. -/
  times : Array RatLit
  /-- The signals. -/
  signals : Array TemporalSignalLit
  /-- The requirement, a tree of operators. -/
  requirement : Json
  /-- The margin by which the signals keep, or miss, their limits (0 if left out). -/
  margin : Option RatLit := none

/-- The field `key` as a fraction. -/
def temporalRat (j : Json) (key : String) : Except String Rat := do
  let v ← j.getObjValAs? RatLit key
  if v.den = 0 then throw s!"{key}: zero denominator"
  pure v.toRat

/-- How deep a requirement may be nested. -/
def temporalDepth : Nat := 64

/-- Parse a requirement; `names` are the signals' names. -/
def parseTemporal (names : Array String) : Nat → Json → Except String Formula
  | 0, _ => throw "requirement: nested too deeply"
  | depth + 1, j => do
    let op ← j.getObjValAs? String "op"
    let sub (key : String) : Except String Formula := do
      parseTemporal names depth (← j.getObjVal? key)
    let window : Except String (Rat × Rat) := do
      let a ← temporalRat j "from"
      let b ← temporalRat j "to"
      unless decide (0 ≤ a) && decide (a ≤ b) do
        throw s!"requirement: {op} needs 0 ≤ from ≤ to, got from {a} to {b}"
      pure (a, b)
    let atom (atLeast : Bool) : Except String Formula := do
      let s ← j.getObjValAs? String "signal"
      let some i := names.idxOf? s | throw s!"requirement: there is no signal \"{s}\""
      pure (.atom i atLeast (← temporalRat j "value"))
    let many (join : Formula → Formula → Formula) : Except String Formula := do
      let parts ← (← j.getObjVal? "of").getArr?
      let parts ← parts.toList.mapM (parseTemporal names depth)
      match parts with
      | [] => throw s!"requirement: {op} needs at least one part"
      | f :: fs => pure (fs.foldl join f)
    match op with
    | "atLeast" => atom true
    | "atMost" => atom false
    | "not" => pure (.not (← sub "of"))
    | "and" => many .and
    | "or" => many .or
    | "implies" => pure (.or (.not (← sub "if")) (← sub "then"))
    | "always" => let (a, b) ← window; pure (.always a b (← sub "of"))
    | "eventually" => let (a, b) ← window; pure (.eventually a b (← sub "of"))
    | "once" => let (a, b) ← window; pure (.once a b (← sub "of"))
    | "historically" => let (a, b) ← window; pure (.historically a b (← sub "of"))
    | "since" => let (a, b) ← window; pure (.since a b (← sub "hold") (← sub "reach"))
    | "until" => let (a, b) ← window; pure (.upTo a b (← sub "hold") (← sub "reach"))
    | _ => throw s!"requirement: unknown operator \"{op}\""

/-- A verified record and requirement. -/
structure VerifiedSignalRequirement where
  /-- The record. -/
  record : Record
  /-- The names of the signals. -/
  names : Array String
  /-- The rate limits, if the reading is between samples. -/
  rate : Option (Array Rat)
  /-- The requirement. -/
  formula : Formula
  /-- The margin. -/
  margin : Rat
  /-- Shown to hold (`true`) or to be violated (`false`) at the first sample time. -/
  holds : Bool
  /-- **Proof** that the times increase. -/
  increasing : record.increasing = true
  /-- **Proof** that every window starts now or later. -/
  forward : formula.forward = true
  /-- **Proof** that there is a sample. -/
  some_sample : 0 < record.times.size
  /-- **Proof** of what the evaluation says for the first cell. -/
  answer : (let c := match rate with
      | some r => record.between r
      | none => record.bySamples
    let e := c.eval margin formula
    (if holds then e.1 else e.2).get 0) = true

/-- Validate a raw certificate, naming the first condition that fails. -/
def verifySignalRequirement (c : SignalRequirementLit) :
    Except String VerifiedSignalRequirement := do
  unless c.kind = "signal-requirement" do
    throw s!"kind: expected \"signal-requirement\", got \"{c.kind}\""
  let n := c.times.size
  if n = 0 then throw "times: at least one sample is needed"
  checkVector "times" c.times n
  if c.signals.isEmpty then throw "signals: at least one signal is needed"
  for s in c.signals do
    checkVector s!"signals \"{s.name}\": values" s.values n
  let names := c.signals.map (·.name)
  unless names.toList.eraseDups.length = names.size do throw "signals: two have the same name"
  let record : Record :=
    { times := c.times.map RatLit.toRat,
      values := c.signals.map fun s => s.values.map RatLit.toRat }
  let rates := c.signals.filterMap (·.rate)
  unless rates.size = 0 || rates.size = c.signals.size do
    throw "signals: give a rate limit for every signal, or for none"
  if rates.any (·.den == 0) then throw "signals: a rate has a zero denominator"
  let rate : Option (Array Rat) :=
    if rates.size = 0 then none else some (rates.map RatLit.toRat)
  let margin ← match c.margin with
    | none => pure 0
    | some m => if m.den = 0 then throw "margin: zero denominator" else pure m.toRat
  unless decide (0 ≤ margin) do throw "margin must be 0 or more"
  let formula ← parseTemporal names temporalDepth c.requirement
  if h : record.increasing = true then
    if hf : formula.forward = true then
      if hs : 0 < record.times.size then
        if let some r := rate then
          unless record.within r do
            throw "signals: a signal changes between two samples by more than its rate allows"
        let cells := match rate with
          | some r => record.between r
          | none => record.bySamples
        let e := cells.eval margin formula
        if ht : e.1.get 0 = true then
          pure ⟨record, names, rate, formula, margin, true, h, hf, hs, ht⟩
        else if hff : e.2.get 0 = true then
          pure ⟨record, names, rate, formula, margin, false, h, hf, hs, hff⟩
        else throw "the requirement is neither shown to hold nor shown to be violated at the \
          first sample: the record may end before a window of it does, a value may be closer to \
          a limit than the margin, or the samples may be too far apart for the rate limit"
      else throw "times: at least one sample is needed"
    else throw "requirement: a window starts before now"
  else throw "times must increase from each sample to the next"

/-- `verifySignalRequirement` of a certificate's JSON value. -/
def verifySignalRequirementOfJson (j : Json) : Except String VerifiedSignalRequirement := do
  let kind ← j.getObjValAs? String "kind"
  let times ← j.getObjValAs? (Array RatLit) "times"
  let signals ← j.getObjValAs? (Array TemporalSignalLit) "signals"
  let requirement ← j.getObjVal? "requirement"
  let margin ← match j.getObjVal? "margin" with
    | .ok m => pure (some (← fromJson? (α := RatLit) m))
    | .error _ => pure none
  verifySignalRequirement { kind, times, signals, requirement, margin }

/-- Parse a JSON string and `verifySignalRequirement` it. -/
def verifySignalRequirementJson (s : String) : Except String VerifiedSignalRequirement := do
  let j ← Json.parse s
  verifySignalRequirementOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreSignalRequirement

open Englib.Run Englib.Cert

/-- Checks `signal-requirement` certificates. -/
def checkSignalRequirement : KindCheck := .custom fun kind contents report => do
  match verifySignalRequirementJson contents with
  | .ok W =>
    let verdict := if W.holds then "requirement-holds" else "requirement-violated"
    let reading := if W.rate.isSome then "between samples" else "at the samples"
    report true [("kind", kind), ("verdict", verdict), ("reading", reading),
      ("samples", W.record.times.size), ("signals", W.names.size),
      ("margin", toString W.margin)]
      (s!"  ({verdict}: {reading}, over {W.record.times.size} samples of {W.names.size} " ++
        s!"signals, margin {W.margin}" ++
        (if W.rate.isSome then "; for every signal within the stated rate limits)"
        else "; nothing is claimed between samples)"))
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "signal-requirement", check := checkSignalRequirement,
    help :=
      "  kind = signal-requirement: a requirement with times (signal temporal logic) holds,\n" ++
      "                          or is violated, on a recorded run\n" }]

end Englib.Cert.Kinds.CoreSignalRequirement
