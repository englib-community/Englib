/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.Availability.Defs

/-!
# Availability certificates (JSON)

An `availability` certificate claims that a system works at least a target share of the time.

```json
{ "kind": "availability", "timeUnit": "hours", "target": {},
  "parts": [ { "name": "pump", "mtbf": {}, "mttr": {}, "copies": 2 } ] }
```

The parts form a chain that must all work. `copies` (default 1): identical copies of which one
is enough. `mtbf`, `mttr`: mean time between failures and mean time to repair, in `timeUnit`.

## Main definitions

* `Cert.AvailabilityLit`, `Cert.VerifiedAvailability`, `Cert.verifyAvailabilityJson`.

## Main statements

* `Cert.VerifiedAvailability.enough` (in `Englib.Cert.Practice.Availability.Meaning`): the system
  works at least the target share of the time.

## Tags

certificate, JSON, availability, MTBF, MTTR, redundancy
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One part of the chain (raw). -/
structure AvailPartLit where
  /-- Its name. -/
  name : String
  /-- Mean time between failures. -/
  mtbf : RatLit
  /-- Mean time to repair. -/
  mttr : RatLit
  /-- Identical copies, one of which is enough (default 1). -/
  copies : Option Nat := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure AvailabilityLit where
  /-- Must be `"availability"`. -/
  kind : String
  /-- Unit of `mtbf` and `mttr`. -/
  timeUnit : String
  /-- The share of the time the system must work, such as 999/1000. -/
  target : RatLit
  /-- The parts. -/
  parts : Array AvailPartLit
  deriving FromJson, ToJson, Repr

/-- A verified availability certificate. -/
structure VerifiedAvailability where
  /-- Number of parts. -/
  n : Nat
  /-- MTBF of each. -/
  mtbf : Fin n → Rat
  /-- MTTR of each. -/
  mttr : Fin n → Rat
  /-- Copies of each. -/
  c : Fin n → Nat
  /-- The target. -/
  target : Rat
  /-- **Proof** of the check. -/
  ok : Availability.CheckQ mtbf mttr c target
  /-- The raw parts and time unit, for the report. -/
  raw : Array AvailPartLit
  /-- The time unit. -/
  timeUnit : String

/-- The most copies the fix adds before it gives up. -/
def availSearch : Nat := 100

/-- Hours in a year (365.25 days), to show downtime per year when times are in hours. -/
def hoursPerYear : Rat := 8766

/-- Availability of the chain, from each part's availability and copies. -/
def chainAvail (as : Array Rat) (cs : Array Nat) : Rat :=
  ((List.range as.size).map fun i => Availability.group (as.getD i 0) (cs.getD i 1)).prod

/-- The index of the group with the lowest availability. -/
def weakestGroup (as : Array Rat) (cs : Array Nat) : Nat :=
  ((List.range as.size).foldl (fun b i => match b with
    | some j => if Availability.group (as.getD i 0) (cs.getD i 1) <
        Availability.group (as.getD j 0) (cs.getD j 1) then some i else some j
    | none => some i) none).getD 0

/-- Copies that pass: one copy at a time added to the weakest group, if found in time. -/
def copiesThatPass (as : Array Rat) (cs : Array Nat) (target : Rat) : Option (Array Nat) :=
  Id.run do
  let mut st := cs
  for _ in [0:availSearch] do
    if target ≤ chainAvail as st then return some st
    st := st.modify (weakestGroup as st) (· + 1)
  return none

/-- A share in words, as a percentage: rounded down for what works, up for what is down. -/
def percentText (q : Rat) (up : Bool) : String := s!"{showShort (roundSig (q * 100) up)}%"

/-- The share of the time something works, as a percentage: 100% minus the downtime rounded up,
so the two always add up to 100% and the share shown is never too high. -/
def worksText (a : Rat) : String := s!"{showShort (100 - roundSig ((1 - a) * 100) true)}%"

/-- Downtime in words: a share, and hours a year when times are in hours. -/
def downText (down : Rat) (timeUnit : String) : String :=
  let hours := showShort (roundSig (down * hoursPerYear) true)
  if timeUnit == "hours" then s!"{percentText down true} of the time, about {hours} hours a year"
  else s!"{percentText down true} of the time"

/-- Validate a raw `availability` certificate. -/
def verifyAvailability (c : AvailabilityLit) : Except String VerifiedAvailability := do
  unless c.kind = "availability" do
    throw s!"kind: expected \"availability\", got \"{c.kind}\""
  checkVector "data" #[c.target] 1
  let n := c.parts.size
  if n = 0 then throw "parts: none given"
  let target := c.target.toRat
  unless target ≤ 1 do throw "target: a share of the time is at most 1 (write 99.9% as 999/1000)"
  for p in c.parts do
    checkVector p.name #[p.mtbf, p.mttr] 2
    unless 0 < p.mtbf.toRat do throw s!"{p.name}: the MTBF must be positive"
    unless 0 ≤ p.mttr.toRat do throw s!"{p.name}: the MTTR cannot be negative"
    if p.copies == some 0 then throw s!"{p.name}: at least 1 copy"
  let as := c.parts.map fun p => Availability.unit p.mtbf.toRat p.mttr.toRat
  let cs := c.parts.map (·.copies.getD 1)
  let mtbf : Fin n → Rat := fun i => (c.parts.getD i default).mtbf.toRat
  let mttr : Fin n → Rat := fun i => (c.parts.getD i default).mttr.toRat
  let cf : Fin n → Nat := fun i => cs.getD i 1
  if h : Availability.CheckQ mtbf mttr cf target then
    pure ⟨n, mtbf, mttr, cf, target, h, c.parts, c.timeUnit⟩
  else
    let all := chainAvail as cs
    let wi := weakestGroup as cs
    let w := c.parts.getD wi default
    -- the repair time the weakest part would need, if it has one copy and the rest allow it
    let rest := chainAvail (as.set! wi 1) cs
    let repair :=
      if cs.getD wi 1 == 1 && 0 < rest && target < rest then
        let need := target / rest
        let t := roundSig (w.mtbf.toRat * (1 - need) / need) false
        s!"; or cut the repair time of {w.name} to {showShort t} {c.timeUnit} (now \
          {showShort w.mttr.toRat})"
      else ""
    let fix := match copiesThatPass as cs target with
      | some st =>
        let adds := (List.range n).filterMap fun i =>
          if cs.getD i 1 < st.getD i 1 then
            some s!"{(c.parts.getD i default).name} to {st.getD i 1} (now {cs.getD i 1})"
          else none
        s!". Fix: raise the copies of {", ".intercalate adds}{repair}"
      | none => s!". No number of copies is enough{repair}"
    throw s!"not available enough: the system works {worksText all} of the time, less \
      than the {showShort (target * 100)}% asked for; it is down {downText (1 - all) c.timeUnit}. \
      The weakest part is {w.name} (works {worksText (Availability.group (as.getD wi 0)
        (cs.getD wi 1))} of the time){fix}"

/-- The report: the availability, the downtime, the weakest part, and copies that could go. -/
def availabilityAdvice (V : VerifiedAvailability) : String :=
  let as := (List.finRange V.n).toArray.map fun i => Availability.unit (V.mtbf i) (V.mttr i)
  let cs := (List.finRange V.n).toArray.map V.c
  let all := chainAvail as cs
  let w := V.raw.getD (weakestGroup as cs) default
  let fewer := (List.range V.n).filterMap fun i =>
    if 1 < cs.getD i 1 && decide (V.target ≤ chainAvail as (cs.modify i (· - 1))) then
      some (V.raw.getD i default).name
    else none
  let f := if fewer.isEmpty then "" else
    s!"; you could drop one copy of any one of these and still pass: {", ".intercalate fewer}"
  s!"available enough: the system works {worksText all} of the time (asked: \
    {showShort (V.target * 100)}%), down {downText (1 - all) V.timeUnit}; the weakest part is \
    {w.name}{f}"

/-- `verifyAvailability` of a certificate's JSON value. -/
def verifyAvailabilityOfJson (j : Json) : Except String VerifiedAvailability := do
  let c ← fromJson? (α := AvailabilityLit) j
  verifyAvailability c

/-- Parse a JSON string and `verifyAvailability` it. -/
def verifyAvailabilityJson (s : String) : Except String VerifiedAvailability := do
  let j ← Json.parse s
  verifyAvailabilityOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeAvailability

open Englib.Run Englib.Cert

/-- Checks `availability` certificates. -/
def checkAvailability : KindCheck := .json fun j => do
  let V ← verifyAvailabilityOfJson j
  pure ("available-enough", s!"  ({availabilityAdvice V}; ",
    ["the MTBF and MTTR of each part (field data or datasheets)", "failures are independent \
      and switching to a copy always works", "every part the system needs is listed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "availability", check := checkAvailability }]

end Englib.Cert.Kinds.PracticeAvailability
