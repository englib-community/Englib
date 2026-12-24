/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Nuclear.Decay.Defs

/-!
# Radioactive-decay certificates (JSON)

A `radioactive-decay` certificate claims that after waiting `wait`, the radioactive substances
left add up to at most `limit`.

```json
{ "kind": "radioactive-decay", "unit": "Bq", "timeUnit": "years", "wait": {}, "limit": {},
  "substances": [ { "name": "Co-60", "amount": {}, "halfLife": {} } ] }
```

`amount` is at the start, in `unit`; `halfLife` and `wait` are in `timeUnit`.

## Main definitions

* `Cert.RadioDecayLit`, `Cert.VerifiedRadioDecay`, `Cert.verifyRadioDecayJson`.

## Main statements

* `Cert.VerifiedRadioDecay.below` (in `Englib.Cert.Resources.Nuclear.Decay.Meaning`): `Σ A₀ ·
  2^(−wait/T) ≤ limit`.

## Implementation notes

The checker counts whole half-lives only, which is on the safe side: up to twice the true amount
may be counted, and the shortest wait it gives can be up to one half-life longer than needed.
No decay chains.

## Tags

certificate, JSON, radioactive decay, half-life, waste, decommissioning
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One substance (raw). -/
structure SubstanceLit where
  /-- Its name, such as `Co-60`. -/
  name : String
  /-- Its amount at the start. -/
  amount : RatLit
  /-- Its half-life. -/
  halfLife : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure RadioDecayLit where
  /-- Must be `"radioactive-decay"`. -/
  kind : String
  /-- Unit of the amounts and the limit. -/
  unit : String
  /-- Unit of the half-lives and the wait. -/
  timeUnit : String
  /-- How long one waits. -/
  wait : RatLit
  /-- The most that may be left. -/
  limit : RatLit
  /-- The substances. -/
  substances : Array SubstanceLit
  deriving FromJson, ToJson, Repr

/-- A verified decay certificate. -/
structure VerifiedRadioDecay where
  /-- Number of substances. -/
  n : Nat
  /-- Amounts at the start. -/
  A₀ : Fin n → Rat
  /-- Half-lives. -/
  T : Fin n → Rat
  /-- The wait. -/
  wait : Rat
  /-- The limit. -/
  limit : Rat
  /-- **Proof** of the check. -/
  ok : Decay.CheckQ A₀ T wait limit
  /-- The report. -/
  text : String

/-- Doublings and halvings in the search for the shortest wait. -/
def decaySearch : Nat := 60

/-- The bound left after `t`, summed. -/
def decayTotal (xs : List (Rat × Rat)) (t : Rat) : Rat :=
  (xs.map fun (a, T) => Decay.leftBoundQ a T t).sum

/-- The shortest wait (rounded up to 3 digits) after which the bound is within `limit`, if one
is found. The bound only falls with time, so rounding up keeps it within. -/
def shortestWait (xs : List (Rat × Rat)) (limit : Rat) : Option Rat := Id.run do
  let ok (t : Rat) := decide (decayTotal xs t ≤ limit)
  let T := (xs.map (·.2)).foldl max 1
  let mut hi := T
  let mut found := ok hi
  for _ in [0:decaySearch] do
    if !found then
      hi := hi * 2
      found := ok hi
  if !found then return none
  let mut lo : Rat := 0
  for _ in [0:decaySearch] do
    let mid := (lo + hi) / 2
    if ok mid then hi := mid else lo := mid
  let r := roundSig hi true
  return some (if ok r then r else hi)

/-- The substance with the most left after `t`, in words. -/
def biggestLeft (names : List String) (xs : List (Rat × Rat)) (t total : Rat) : String :=
  let ys := (names.zip xs).map fun (nm, a, T) => (nm, Decay.leftBoundQ a T t)
  match ys.foldl (fun b y => match b with
      | some z => if z.2 < y.2 then some y else some z
      | none => some y) none with
  | some (nm, v) =>
    if total = 0 then "" else
      s!"; most of it is {nm} ({showShort (roundSig (v / total * 100) true)}%)"
  | none => ""

/-- Validate a raw `decay` certificate. -/
def verifyRadioDecay (c : RadioDecayLit) : Except String VerifiedRadioDecay := do
  unless c.kind = "radioactive-decay" do
    throw s!"kind: expected \"radioactive-decay\", got \"{c.kind}\""
  checkVector "data" #[c.wait, c.limit] 2
  let n := c.substances.size
  if n = 0 then throw "substances: none given"
  for s in c.substances do
    checkVector s.name #[s.amount, s.halfLife] 2
    unless 0 ≤ s.amount.toRat do throw s!"{s.name}: the amount cannot be negative"
    unless 0 < s.halfLife.toRat do throw s!"{s.name}: the half-life must be positive"
  let t := c.wait.toRat
  let limit := c.limit.toRat
  if t < 0 then throw "wait: cannot be negative"
  let A₀ : Fin n → Rat := fun i => (c.substances.getD i default).amount.toRat
  let T : Fin n → Rat := fun i => (c.substances.getD i default).halfLife.toRat
  let xs := c.substances.toList.map fun s => (s.amount.toRat, s.halfLife.toRat)
  let names := c.substances.toList.map (·.name)
  let left := decayTotal xs t
  if h : Decay.CheckQ A₀ T t limit then
    pure ⟨n, A₀, T, t, limit, h, s!"after {showShort t} {c.timeUnit}, at most {showShort left} \
      {c.unit} left (whole half-lives counted), limit {showShort limit} {c.unit}\
      {biggestLeft names xs t left}"⟩
  else
    let fix := match shortestWait xs limit with
      | some w => s!". Fix: wait at least {showShort w} {c.timeUnit}"
      | none => ". No wait found that is long enough: lower the amounts"
    throw s!"after {showShort t} {c.timeUnit}, up to {showShort left} {c.unit} may be left \
      (whole half-lives counted), more than the {showShort limit} {c.unit} allowed\
      {beyondText left limit}{biggestLeft names xs t left}{fix}"

/-- `verifyRadioDecay` of a certificate's JSON value. -/
def verifyRadioDecayOfJson (j : Json) : Except String VerifiedRadioDecay := do
  let c ← fromJson? (α := RadioDecayLit) j
  verifyRadioDecay c

/-- Parse a JSON string and `verifyRadioDecay` it. -/
def verifyRadioDecayJson (s : String) : Except String VerifiedRadioDecay := do
  let j ← Json.parse s
  verifyRadioDecayOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesNuclearDecay

open Englib.Run Englib.Cert

/-- Checks `radioactive-decay` certificates. -/
def checkRadioactiveDecay : KindCheck := .json fun j => do
  let V ← verifyRadioDecayOfJson j
  pure ("decayed-below-limit", s!"  ({V.text}; ",
    ["the amounts at the start (measured or computed)", "the half-lives",
      "no substance is made by the decay of another"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "radioactive-decay", check := checkRadioactiveDecay }]

end Englib.Cert.Kinds.ResourcesNuclearDecay
