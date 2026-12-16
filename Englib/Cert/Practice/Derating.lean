/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.Derating
public import Englib.Electronics.Components

/-!
# Derating certificates (JSON)

A `derating` certificate claims that every part stays within its derated rating: its worst load
is at most the derating factor times its rating.

```json
{ "kind": "derating", "rule": "the derating rule followed", "strict": false,
  "parts": [ { "name": "R3", "quantity": "power", "unit": "W", "rating": {}, "load": {},
               "factor": {}, "status": "active" } ] }
```

`part` (optional): a part number from Englib's catalog (`Components.parts`), such as
`"1N4007"`. Then leave out `rating`: it is read from the catalog (units V, A, W, °C). A part that
fails is offered the first part of the same kind that passes.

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

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One rated quantity of a part (raw). -/
structure DeratedLit where
  /-- The part's name, such as `R3` or `C12`. -/
  name : String
  /-- What is rated, such as `power`. -/
  quantity : String
  /-- Its unit, such as `W`. -/
  unit : String
  /-- The rating from the datasheet (leave out with a catalog `part`). -/
  rating : Option RatLit := none
  /-- A part number from the catalog, such as `1N4007`. -/
  part : Option String := none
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

/-- The unit of each rated quantity in the parts catalog. -/
def catalogUnits : List (String × String) :=
  [("voltage", "V"), ("current", "A"), ("power", "W"), ("temperature", "°C")]

/-- The rating of an entry: given, or read from the parts catalog. -/
def ratingOf (x : DeratedLit) : Except String ℚ :=
  match x.part, x.rating with
  | none, some r => if r.den == 0 then throw s!"{x.name}: zero denominator" else pure r.toRat
  | none, none => throw s!"{x.name}: give its rating, or a catalog part such as \"1N4007\""
  | some _, some _ => throw s!"{x.name}: give either a catalog part or a rating, not both"
  | some pn, none => match Components.parts.find? pn with
    | none => throw s!"{x.name}: \"{pn}\" is not in the parts catalog \
        ({", ".intercalate Components.parts.names})"
    | some p => match p.rating? x.quantity, catalogUnits.lookup x.quantity with
      | some r, some u =>
        if x.unit == u then pure r
        else throw s!"{x.name}: the catalog gives the {x.quantity} of {pn} in {u}, not {x.unit}"
      | _, _ => throw s!"{x.name}: the catalog has no {x.quantity} rating for {pn} (it has: \
          {", ".intercalate (p.ratings.map (·.1))})"

/-- The fix for an entry over its derated rating: another catalog part of the same kind that
passes, or the rating needed. -/
def partFix (x : DeratedLit) (p : Derating.Part) : String :=
  let need := roundSig (p.load / p.factor) true
  let other := x.part.bind fun pn => (Components.parts.find? pn).bind fun cp =>
    Components.replacement cp.kind x.quantity fun r => decide (p.load ≤ p.factor * r)
  match other with
  | some o =>
    let r := (((Components.parts.find? o).bind (·.rating? x.quantity))).getD 0
    s!"use a {o} ({showShort r} {x.unit}), or any part rated at least {showShort need} {x.unit}"
  | none => s!"a part rated at least {showShort need} {x.unit}"

/-- Validate a raw `derating` certificate. -/
def verifyDerating (c : DeratingLit) : Except String VerifiedDerating := do
  unless c.kind = "derating" do throw s!"kind: expected \"derating\", got \"{c.kind}\""
  let n := c.parts.size
  if n = 0 then throw "parts: none given"
  let mut bad : Array String := #[]
  let mut warn : Array String := #[]
  let mut ratings : Array ℚ := #[]
  for x in c.parts do
    let rating ← ratingOf x
    ratings := ratings.push rating
    if #[x.load, x.factor].any (·.den == 0) then
      throw s!"{x.name}: zero denominator"
    let p : Derating.Part := ⟨rating, x.load.toRat, x.factor.toRat⟩
    let what := s!"{x.name} ({x.quantity})"
    if !(decide (0 < p.factor ∧ p.factor ≤ 1)) then
      bad := bad.push s!"{what}: the derating factor must be above 0 and at most 1"
    else if p.load < 0 then bad := bad.push s!"{what}: the load is negative"
    else if !(decide p.Ok) then
      let allowed := p.factor * p.rating
      bad := bad.push s!"{what} carries {showShort p.load} {x.unit}, more than the \
        {showShort allowed} {x.unit} allowed ({showShort (roundSig (p.factor * 100) true)}% of \
        {showShort p.rating} {x.unit}){beyondText p.load allowed}. Fix: {partFix x p}"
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
    ⟨ratings.getD i 0, x.load.toRat, x.factor.toRat⟩
  if h : ∀ i, (parts i).Ok then pure ⟨n, parts, h, c.parts, warn.toList⟩
  else throw "derating: the check does not close (a problem in the checker: please report)"

/-- For each catalog part of the design (by its name in the design), another catalog part of the
same kind that passes all of that part's entries too: a second source. -/
def secondSources (raw : Array DeratedLit) : String :=
  let named := (raw.toList.filterMap fun x => x.part.map (x.name, ·)).eraseDups
  let found := named.filterMap fun (who, pn) => do
    let cp ← Components.parts.find? pn
    let entries := raw.toList.filter (·.name == who)
    let alt ← Components.parts.items.find? fun (n, p) =>
      n != pn && p.kind == cp.kind && entries.all fun x =>
        match p.rating? x.quantity with
        | some r => decide (x.load.toRat ≤ x.factor.toRat * r)
        | none => false
    pure s!"{who} ({pn}): {alt.1}"
  let none := named.filter fun (who, _) => !found.any (·.startsWith s!"{who} (")
  let a := if found.isEmpty then "" else s!"; other catalog parts that also pass: \
    {", ".intercalate found}"
  let b := if none.isEmpty then "" else s!"; no other catalog part passes for \
    {", ".intercalate (none.map fun (w, p) => s!"{w} ({p})")}"
  a ++ b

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
  s!"{V.n} rated values, each within its derated rating{mostText}{w}{secondSources V.raw}"

/-- Parse a JSON string and `verifyDerating` it. -/
def verifyDeratingJson (s : String) : Except String VerifiedDerating := do
  let j ← Json.parse s
  let c ← fromJson? (α := DeratingLit) j
  verifyDerating c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeDerating

open Englib.Run Englib.Cert

/-- Checks `derating` certificates. -/
def checkDerating : KindCheck := .simple fun contents => do
  let V ← verifyDeratingJson contents
  pure ("within-derated-rating", s!"  ({deratingAdvice V}; ",
    ["ratings from the datasheets", "worst loads from the design", "the derating rule"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "derating", check := checkDerating }]

end Englib.Cert.Kinds.PracticeDerating
