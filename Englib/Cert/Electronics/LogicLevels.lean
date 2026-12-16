/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.LogicLevels

/-!
# Logic-level certificates (JSON)

A `logic-levels` certificate lists links between chips and claims that each input reads each
output right, with a noise margin, and is never driven above its largest voltage.

```json
{ "kind": "logic-levels", "margin": {},
  "links": [ { "name": "SPI clock",
               "driver": { "vol": {}, "voh": {}, "top": {} },
               "receiver": { "family": "CMOS", "supply": {}, "vmax": {} } } ] }
```

Volts. `driver`: from its datasheet, `vol` (largest low), `voh` (smallest high), `top` (largest
high, usually its supply). `receiver`: either `family` `TTL` or `CMOS` (then the thresholds are
the usual ones, CMOS from its `supply`), or `vil` and `vih` from its datasheet; and always `vmax`,
the largest voltage it takes. `margin` (optional, default 0): the noise margin wanted.

## Main definitions

* `Cert.LogicLevelsLit`, `Cert.VerifiedLogicLevels`, `Cert.verifyLogicLevelsJson`.

## Main statements

* `Cert.VerifiedLogicLevels.ok`: every link is read right and never overdriven.

## Tags

certificate, JSON, logic level, noise margin, interface
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A driver's levels (raw). -/
structure DriverLit where
  /-- Largest low output. -/
  vol : RatLit
  /-- Smallest high output. -/
  voh : RatLit
  /-- Largest high output. -/
  top : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A receiver's levels (raw). -/
structure ReceiverLit where
  /-- `TTL` or `CMOS`, for the usual thresholds. -/
  family : Option String := none
  /-- The supply of a CMOS input. -/
  supply : Option RatLit := none
  /-- Largest voltage read as low (instead of `family`). -/
  vil : Option RatLit := none
  /-- Smallest voltage read as high (instead of `family`). -/
  vih : Option RatLit := none
  /-- Largest voltage it takes. -/
  vmax : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- One link (raw). -/
structure LinkLit where
  /-- Its name, such as `SPI clock`. -/
  name : String
  /-- What drives it. -/
  driver : DriverLit
  /-- What reads it. -/
  receiver : ReceiverLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure LogicLevelsLit where
  /-- Must be `"logic-levels"`. -/
  kind : String
  /-- The noise margin wanted (V, default 0). -/
  margin : Option RatLit := none
  /-- The links. -/
  links : Array LinkLit
  deriving FromJson, ToJson, Repr

/-- A verified logic-levels certificate. -/
structure VerifiedLogicLevels where
  /-- Number of links. -/
  n : ℕ
  /-- The outputs. -/
  outs : Fin n → LogicLevels.Output
  /-- The inputs. -/
  ins : Fin n → LogicLevels.Input
  /-- The margin. -/
  margin : ℚ
  /-- **Proof** of the check. -/
  ok : ∀ i, LogicLevels.Ok (outs i) (ins i) margin
  /-- The report. -/
  text : String

/-- **Every link is read right, with the margin, and never overdriven.** -/
theorem VerifiedLogicLevels.reads (V : VerifiedLogicLevels) (i : Fin V.n) {v : ℚ} :
    ((V.outs i).voh ≤ v → (V.ins i).vih + V.margin ≤ v) ∧
      (v ≤ (V.outs i).vol → v + V.margin ≤ (V.ins i).vil) ∧
      (v ≤ (V.outs i).top → v ≤ (V.ins i).vmax) :=
  ⟨LogicLevels.reads_high (V.ok i), LogicLevels.reads_low (V.ok i),
    LogicLevels.no_overvoltage (V.ok i)⟩

/-- The input's levels: from its family, or from its datasheet values. -/
def inputOf (l : LinkLit) : Except String LogicLevels.Input := do
  let r := l.receiver
  checkVector l.name #[r.vmax] 1
  match r.family, r.vil, r.vih with
  | some "TTL", none, none => pure (LogicLevels.Input.ttl r.vmax.toRat)
  | some "CMOS", none, none => match r.supply with
    | some s =>
      checkVector l.name #[s] 1
      pure (LogicLevels.Input.cmos s.toRat r.vmax.toRat)
    | none => throw s!"{l.name}: a CMOS input needs its supply"
  | some f, none, none => throw s!"{l.name}: the family \"{f}\" is not TTL or CMOS: give vil \
      and vih from the datasheet"
  | none, some a, some b =>
    checkVector l.name #[a, b] 2
    pure ⟨a.toRat, b.toRat, r.vmax.toRat⟩
  | none, _, _ => throw s!"{l.name}: give the receiver's family (TTL or CMOS) or its vil and vih"
  | some _, _, _ => throw s!"{l.name}: give the receiver's family or its vil and vih, not both"

/-- What is wrong with a link, in plain words, with the usual fix; empty if nothing. -/
def linkProblems (l : LinkLit) (o : LogicLevels.Output) (i : LogicLevels.Input) (m : ℚ) :
    List String :=
  let v (q : ℚ) := s!"{showShort q} V"
  let mtext := if m = 0 then "" else s!" (with the {v m} margin)"
  let high := if i.vih + m ≤ o.voh then [] else
    let fix := if l.receiver.family == some "CMOS" && o.top < i.vmax then
      "use a level shifter, or an input with TTL levels (such as 74HCT), which reads 2 V as high"
      else "use a level shifter"
    [s!"{l.name}: a high may be only {v o.voh}, but the input needs {v (i.vih + m)} to read it \
      as high{mtext}. Fix: {fix}"]
  let low := if o.vol + m ≤ i.vil then [] else
    [s!"{l.name}: a low may be as high as {v o.vol}, but the input reads only up to \
      {v (i.vil - m)} as low{mtext}. Fix: use a level shifter, or a driver with a lower low"]
  let over := if o.top ≤ i.vmax then [] else
    [s!"{l.name}: the output can reach {v o.top}, more than the {v i.vmax} the input takes. \
      Fix: use a level shifter, or an input that takes {v o.top}"]
  high ++ low ++ over

/-- How many problems a refusal lists at most. -/
def levelsShown : ℕ := 5

/-- Validate a raw `logic-levels` certificate. -/
def verifyLogicLevels (c : LogicLevelsLit) : Except String VerifiedLogicLevels := do
  unless c.kind = "logic-levels" do
    throw s!"kind: expected \"logic-levels\", got \"{c.kind}\""
  let n := c.links.size
  if n = 0 then throw "links: none given"
  let m := (c.margin.map (·.toRat)).getD 0
  if (c.margin.map (·.den == 0)).getD false then throw "margin: zero denominator"
  let mut outsA : Array LogicLevels.Output := #[]
  let mut insA : Array LogicLevels.Input := #[]
  let mut bad : Array String := #[]
  -- the smallest margin left, for the report
  let mut least : Option (ℚ × String) := none
  for l in c.links do
    let d := l.driver
    checkVector l.name #[d.vol, d.voh, d.top] 3
    let o : LogicLevels.Output := ⟨d.vol.toRat, d.voh.toRat, d.top.toRat⟩
    let i ← inputOf l
    outsA := outsA.push o
    insA := insA.push i
    bad := bad ++ (linkProblems l o i m).toArray
    for (q, what) in [(o.voh - i.vih, "high"), (i.vil - o.vol, "low")] do
      if (least.map fun (x, _) => decide (q < x)).getD true then
        least := some (q, s!"{l.name} when {what}, {showShort q} V")
  unless bad.isEmpty do
    let more := if bad.size > levelsShown then s!" (and {bad.size - levelsShown} more)" else ""
    throw s!"{"; ".intercalate (bad.toList.take levelsShown)}{more}"
  let outs : Fin n → LogicLevels.Output := fun k => outsA.getD k ⟨0, 0, 0⟩
  let ins : Fin n → LogicLevels.Input := fun k => insA.getD k ⟨0, 0, 0⟩
  if h : ∀ k, LogicLevels.Ok (outs k) (ins k) m then
    let t := match least with
      | some (_, txt) => s!"; the least room against noise: {txt}"
      | none => ""
    pure ⟨n, outs, ins, m, h, s!"{n} links, each read right and never overdriven{t}"⟩
  else throw "logic-levels: the check does not close (a problem in the checker: please report)"

/-- Parse a JSON string and `verifyLogicLevels` it. -/
def verifyLogicLevelsJson (s : String) : Except String VerifiedLogicLevels := do
  let j ← Json.parse s
  let c ← fromJson? (α := LogicLevelsLit) j
  verifyLogicLevels c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsLogicLevels

open Englib.Run Englib.Cert

/-- Checks `logic-levels` certificates. -/
def checkLogicLevels : KindCheck := .simple fun contents => do
  let V ← verifyLogicLevelsJson contents
  pure ("levels-ok", s!"  ({V.text}; ",
    ["the levels from the datasheets, at the real load current", "every link is listed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "logic-levels", check := checkLogicLevels }]

end Englib.Cert.Kinds.ElectronicsLogicLevels
