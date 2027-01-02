/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.Reliability.ProofTest.Defs

/-!
# Demand failure probability certificates (JSON)

A `demand-failure-probability` certificate: the `groups` of equal channels a safety function needs,
each with its number of `channels`, how many are `needed`, the rate per hour of dangerous failures
found only by the proof test (`undetected`) and reported by diagnostics (`detected`, default 0),
the fractions of them that strike all channels together (`beta`, `betaDetected`, default 0), the
`testInterval`, the time to `repair` after a test and to `restore` after a diagnostic (hours,
default 0); and either a bound `atMost` on the average probability that the function is down, or a
value `moreThan` which it exceeds.

```json
{ "kind": "demand-failure-probability",
  "groups": [ { "name": "pressure sensors", "channels": 3, "needed": 2,
                "undetected": "1/500000", "beta": "1/10", "testInterval": 8760, "repair": 8 } ],
  "atMost": "1/500" }
```

## Main definitions

* `Cert.ProofTestLit`, `Cert.VerifiedProofTest`, `Cert.verifyProofTestJson`.

## Main statements

In `Englib.Cert.Core.Reliability.ProofTest.Meaning`:

* `Cert.VerifiedProofTest.sum_average_le`: **the average probability of being down is at most
  `atMost`**.
* `Cert.VerifiedProofTest.exists_lt_average`: **or it is above `moreThan`**.

## Tags

certificate, JSON, functional safety, redundancy, proof test, common cause
-/

@[expose] public section

open Englib.Run Englib.ProofTest

namespace Englib.Cert

/-- One group of equal channels. -/
structure ChannelGroupLit where
  /-- Name (for messages). -/
  name : String
  /-- Number of channels. -/
  channels : Nat
  /-- How many of them must work. -/
  needed : Nat
  /-- Dangerous failures per hour found only by the proof test. -/
  undetected : RatLit
  /-- Dangerous failures per hour reported by diagnostics. -/
  detected : Option RatLit := none
  /-- Fraction of the undetected failures striking all channels. -/
  beta : Option RatLit := none
  /-- Fraction of the detected failures striking all channels. -/
  betaDetected : Option RatLit := none
  /-- Hours between proof tests. -/
  testInterval : RatLit
  /-- Hours to repair a failure found by a test. -/
  repair : Option RatLit := none
  /-- Hours to restore after a diagnostic reports. -/
  restore : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure ProofTestLit where
  /-- Must be `"demand-failure-probability"`. -/
  kind : String
  /-- The groups, all of them needed. -/
  groups : Array ChannelGroupLit
  /-- The claimed bound from above. -/
  atMost : Option RatLit := none
  /-- Or the value claimed to be exceeded. -/
  moreThan : Option RatLit := none
  deriving FromJson, ToJson

/-- The largest number of channels of a group. -/
def maxChannels : Nat := 32

/-- The largest number of groups. -/
def maxGroups : Nat := 1000

/-- The claim of a certificate. -/
inductive ProofTestClaim where
  /-- The probability is at most this. -/
  | atMost (limit : Rat)
  /-- The probability is above this. -/
  | moreThan (limit : Rat)

/-- A verified `demand-failure-probability` certificate. -/
structure VerifiedProofTest where
  /-- The groups. -/
  groups : List Group
  /-- The claim. -/
  claim : ProofTestClaim
  /-- The bound from above found. -/
  upper : Rat
  /-- The bound from below found. -/
  lower : Rat
  /-- **Proof**: every group's numbers make sense. -/
  ok : (groups.all Group.ok) = true
  /-- **Proof**: the claim follows from the bounds. -/
  holds : match claim with
    | .atMost a => upperAll groups ≤ a
    | .moreThan a => ∃ g ∈ groups, a < g.lower

/-- A number of a certificate, with a nonzero denominator. -/
def proofTestRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- The group of a literal. -/
def channelGroup (x : ChannelGroupLit) : Except String Group := do
  let what := s!"group \"{x.name}\""
  if maxChannels < x.channels then throw s!"{what}: at most {maxChannels} channels"
  let opt (q : Option RatLit) : Except String Rat := match q with
    | some q => proofTestRat what q
    | none => pure 0
  let g : Group :=
    { channels := x.channels, needed := x.needed, undetected := ← proofTestRat what x.undetected,
      detected := ← opt x.detected, beta := ← opt x.beta, betaDetected := ← opt x.betaDetected,
      interval := ← proofTestRat what x.testInterval, repair := ← opt x.repair,
      restore := ← opt x.restore }
  unless g.ok do
    throw s!"{what}: 1 ≤ needed ≤ channels, rates and times not negative, testInterval above 0, \
      fractions between 0 and 1"
  pure g

/-- Validate a raw `demand-failure-probability` certificate. -/
def verifyProofTest (c : ProofTestLit) : Except String VerifiedProofTest := do
  unless c.kind = "demand-failure-probability" do
    throw s!"kind: expected \"demand-failure-probability\", got \"{c.kind}\""
  if c.groups.isEmpty then throw "groups: give at least one"
  if maxGroups < c.groups.size then throw s!"groups: at most {maxGroups}"
  let groups ← c.groups.toList.mapM channelGroup
  if ok : (groups.all Group.ok) = true then
    let upper := upperAll groups
    let lower := lowerAll groups
    match c.atMost, c.moreThan with
    | some q, none =>
      let a ← proofTestRat "atMost" q
      if h : upper ≤ a then pure { groups, claim := .atMost a, upper, lower, ok, holds := h }
      else throw s!"atMost: the bound from above is {showShort upper}, not at most {showShort a}\
        {if a < lower then " (and the probability is above it)" else ""}"
    | none, some q =>
      let a ← proofTestRat "moreThan" q
      if h : groups.any (fun g => decide (a < g.lower)) = true then
        pure { groups, claim := .moreThan a, upper, lower, ok
               holds := by simpa [List.any_eq_true] using h }
      else throw s!"moreThan: the bound from below is {showShort lower}, not above {showShort a}"
    | _, _ => throw "give one of atMost and moreThan"
  else throw "groups: numbers that make no sense"

/-- `verifyProofTest` of a certificate's JSON value. -/
def verifyProofTestOfJson (j : Json) : Except String VerifiedProofTest := do
  verifyProofTest (← fromJson? (α := ProofTestLit) j)

/-- Parse a JSON string and `verifyProofTest` it. -/
def verifyProofTestJson (s : String) : Except String VerifiedProofTest := do
  let j ← Json.parse s
  verifyProofTestOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreReliabilityProofTest

open Englib.Run Englib.Cert

/-- Checks `demand-failure-probability` certificates. -/
def checkProofTest : KindCheck := .json fun j => do
  let V ← verifyProofTestOfJson j
  let assumed := ["failure rates are constant and each proof test finds every failure",
    "channels fail on their own except for the stated common fractions"]
  match V.claim with
  | .atMost _ => pure ("probability-bounded",
      s!"  (on average the function is down with probability at most {showShort V.upper}; ", assumed)
  | .moreThan a => pure ("probability-too-high",
      s!"  (on average the function is down with probability above {showShort a}: at least \
        {showShort V.lower}; ", assumed)

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "demand-failure-probability", check := checkProofTest }]

end Englib.Cert.Kinds.CoreReliabilityProofTest
