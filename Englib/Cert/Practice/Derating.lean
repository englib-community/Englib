/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Practice.Derating

/-!
# Derating certificates (JSON)

A `derating` certificate claims that every part stays within its derated rating: its worst load
is at most the derating factor times its rating.

```json
{ "kind": "derating", "rule": "the derating rule followed", "strict": false,
  "parts": [ { "name": "R3", "quantity": "power", "unit": "W", "rating": {}, "load": {},
               "factor": {}, "status": "active" } ] }
```

`status` (optional): `active`, `nrnd` (not recommended for new designs) or `obsolete` (no
longer made). An `nrnd` or `obsolete` part gives a warning, or a refusal with `"strict": true`.

## Main definitions

* `Cert.DeratingLit`, `Cert.VerifiedDerating`, `Cert.verifyDeratingJson`.

## Main statements

* `Cert.VerifiedDerating.within`: every part's load is within its derated rating, and so within
  its rating.

## Tags

certificate, JSON, derating, rating, obsolescence
-/

open Lean

namespace Englib.Cert

/-- One rated quantity of a part (raw). -/
structure DeratedLit where
  /-- The part's name, such as `R3` or `C12`. -/
  name : String
  /-- What is rated, such as `power`. -/
  quantity : String
  /-- Its unit, such as `W`. -/
  unit : String
  /-- The rating from the datasheet. -/
  rating : RatLit
  /-- The worst load in the design. -/
  load : RatLit
  /-- The derating factor: the share of the rating allowed. -/
  factor : RatLit
  /-- `active`, `nrnd` or `obsolete`, if known. -/
  status : Option String := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure DeratingLit where
  /-- Must be `"derating"`. -/
  kind : String
  /-- The derating rule followed (for the report). -/
  rule : Option String := none
  /-- Refuse parts that are not recommended for new designs or no longer made. -/
  strict : Option Bool := none
  /-- The rated quantities of the parts. -/
  parts : Array DeratedLit
  deriving FromJson, ToJson, Repr

/-- A verified derating certificate. -/
structure VerifiedDerating where
  /-- Number of entries. -/
  n : ℕ
  /-- The entries. -/
  parts : Fin n → Derating.Part
  /-- **Proof** of the check. -/
  ok : ∀ i, (parts i).Ok
  /-- The raw entries, for the report. -/
  raw : Array DeratedLit
  /-- Warnings about part status. -/
  warnings : List String

/-- **Every part's load is within its derated rating, and so within its rating.** -/
theorem VerifiedDerating.within (V : VerifiedDerating) (i : Fin V.n) :
    (V.parts i).load ≤ (V.parts i).factor * (V.parts i).rating ∧
      (V.parts i).load ≤ (V.parts i).rating :=
  ⟨(V.ok i).2.2.2, Derating.Part.load_le_rating (V.ok i)⟩

/-- The statuses that are not for new designs, with their meaning. -/
def statusWords : List (String × String) :=
  [("nrnd", "not recommended for new designs"), ("obsolete", "no longer made")]

/-- How many problems a refusal lists at most. -/
def deratingShown : ℕ := 5

/-- Validate a raw `derating` certificate. -/
def verifyDerating (c : DeratingLit) : Except String VerifiedDerating := do
  unless c.kind = "derating" do throw s!"kind: expected \"derating\", got \"{c.kind}\""
  let n := c.parts.size
  if n = 0 then throw "parts: none given"
  let mut bad : Array String := #[]
  let mut warn : Array String := #[]
  for x in c.parts do
    if #[x.rating, x.load, x.factor].any (·.den == 0) then
      throw s!"{x.name}: zero denominator"
    let p : Derating.Part := ⟨x.rating.toRat, x.load.toRat, x.factor.toRat⟩
    let what := s!"{x.name} ({x.quantity})"
    if !(decide (0 < p.factor ∧ p.factor ≤ 1)) then
      bad := bad.push s!"{what}: the derating factor must be above 0 and at most 1"
    else if p.load < 0 then bad := bad.push s!"{what}: the load is negative"
    else if !(decide p.Ok) then
      let allowed := p.factor * p.rating
      bad := bad.push s!"{what} carries {showShort p.load} {x.unit}, more than the \
        {showShort allowed} {x.unit} allowed ({showShort (roundSig (p.factor * 100) true)}% of \
        {showShort p.rating} {x.unit}){beyondText p.load allowed}. Fix: a part rated at least \
        {showShort (roundSig (p.load / p.factor) true)} {x.unit}"
    match x.status with
    | none | some "active" => pure ()
    | some s => match statusWords.lookup s with
      | some meaning => warn := warn.push s!"{x.name} is {meaning}"
      | none => throw s!"{x.name}: the status \"{s}\" is not one of active, nrnd, obsolete"
  if c.strict == some true then
    bad := bad ++ warn.map (· ++ " (strict mode)")
  unless bad.isEmpty do
    let more := if bad.size > deratingShown then s!" (and {bad.size - deratingShown} more)"
      else ""
    throw s!"{"; ".intercalate (bad.toList.take deratingShown)}{more}"
  let parts : Fin n → Derating.Part := fun i =>
    let x := c.parts.getD i default
    ⟨x.rating.toRat, x.load.toRat, x.factor.toRat⟩
  if h : ∀ i, (parts i).Ok then pure ⟨n, parts, h, c.parts, warn.toList⟩
  else throw "derating: the check does not close (a problem in the checker: please report)"

/-- The part closest to its derated rating, and any status warnings, in words. -/
def deratingAdvice (V : VerifiedDerating) : String :=
  let most := (List.finRange V.n).foldl (fun b i => match b with
    | some j => if (V.parts j).usage < (V.parts i).usage then some i else some j
    | none => some i) none
  let mostText := match most with
    | some i =>
      let x := V.raw.getD i default
      s!"; closest to its limit: {x.name} ({x.quantity}) uses \
        {showShort (roundSig ((V.parts i).usage * 100) true)}% of its derated rating"
    | none => ""
  let w := if V.warnings.isEmpty then "" else s!"; warning: {"; ".intercalate V.warnings}"
  s!"{V.n} rated values, each within its derated rating{mostText}{w}"

/-- Parse a JSON string and `verifyDerating` it. -/
def verifyDeratingJson (s : String) : Except String VerifiedDerating := do
  let j ← Json.parse s
  let c ← fromJson? (α := DeratingLit) j
  verifyDerating c

end Englib.Cert
