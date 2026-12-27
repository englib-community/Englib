/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.MixUps.Defs
public import Std.Data.HashMap

/-!
# Mix-up certificates (JSON)

A `mix-ups` certificate lists parts (or plugs) with their fit keys, and the zones where they are
within reach of each other. It claims that no part fits another's place in its zone, and that
none can go in the wrong way round.

```json
{ "kind": "mix-ups",
  "parts": [ { "name": "oil sensor plug", "fit": "DT 2-pin, key A", "way": "keyed" },
             { "name": "water sensor plug", "fit": "DT 2-pin, key B", "way": "keyed" } ],
  "zones": [ { "name": "engine bay", "parts": ["oil sensor plug", "water sensor plug"] } ] }
```

`fit`: what decides where the part fits. `way`: `any` (works either way round), `keyed` (fits
one way only) or `unkeyed` (its direction matters, but nothing stops the wrong way). `zones`
(optional): without it, all parts are in one zone. List each different part once.

## Main definitions

* `Cert.MixUpsLit`, `Cert.VerifiedMixUps`, `Cert.verifyMixUpsJson`.

## Main statements

* `Cert.VerifiedMixUps.no_swap`: in a zone, two parts with the same fit are the same part.
* `Cert.VerifiedMixUps.right_way`: every part works either way or fits one way only.

## Tags

certificate, JSON, mistake-proofing, poka-yoke, connector, keying
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A part (raw). -/
structure MixPartLit where
  /-- Its name. -/
  name : String
  /-- What decides where it fits. -/
  fit : String
  /-- `any`, `keyed` or `unkeyed`. -/
  way : String
  deriving FromJson, ToJson, Repr, Inhabited

/-- A zone (raw). -/
structure MixZoneLit where
  /-- Its name. -/
  name : String
  /-- The parts within reach of each other there. -/
  parts : Array String
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure MixUpsLit where
  /-- Must be `"mix-ups"`. -/
  kind : String
  /-- The parts. -/
  parts : Array MixPartLit
  /-- The zones; all parts in one zone if left out. -/
  zones : Option (Array MixZoneLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified mix-ups certificate. -/
structure VerifiedMixUps where
  /-- Number of parts. -/
  n : Nat
  /-- Fit keys. -/
  key : Fin n → String
  /-- Which way round. -/
  way : Fin n → MixUps.Way
  /-- The zones. -/
  zones : Array (Array (Fin n))
  /-- The part each fit key names, in each zone. -/
  rep : Nat → String → Fin n
  /-- **Proof** of the check. -/
  ok : MixUps.Check key way zones rep
  /-- The report. -/
  text : String

/-- How many problems a refusal lists at most. -/
def mixShown : Nat := 5

/-- Validate a raw `mix-ups` certificate. -/
def verifyMixUps (c : MixUpsLit) : Except String VerifiedMixUps := do
  unless c.kind = "mix-ups" do throw s!"kind: expected \"mix-ups\", got \"{c.kind}\""
  let n := c.parts.size
  if hn : n = 0 then throw "parts: none given"
  else
  let toFin (i : Nat) : Fin n := if h : i < n then ⟨i, h⟩ else ⟨0, Nat.pos_of_ne_zero hn⟩
  let mut index : Std.HashMap String Nat := {}
  let mut ways : Array MixUps.Way := #[]
  let mut bad : Array String := #[]
  for p in c.parts do
    if index.contains p.name then throw s!"parts: \"{p.name}\" is listed twice"
    index := index.insert p.name index.size
    match p.way with
    | "any" => ways := ways.push .any
    | "keyed" => ways := ways.push .keyed
    | "unkeyed" =>
      ways := ways.push .unkeyed
      bad := bad.push s!"\"{p.name}\" can go in the wrong way round: its direction matters, \
        but nothing stops it. Fix: add a key, a pin or a shape that fits one way only"
    | w => throw s!"part \"{p.name}\": way must be \"any\", \"keyed\" or \"unkeyed\", not \"{w}\""
  let zonesLit : Array MixZoneLit := c.zones.getD #[⟨"the assembly", c.parts.map (·.name)⟩]
  needSome "zones" "zone" zonesLit.size
  let mut zones : Array (Array Nat) := #[]
  for z in zonesLit do
    let mut row : Array Nat := #[]
    for nm in z.parts do
      let some i := index.get? nm
        | throw s!"zone \"{z.name}\": there is no part \"{nm}\" in \"parts\""
      row := row.push i
    zones := zones.push row
  -- in each zone, the part each fit key names; parts that share a key are reported
  let fitOf (i : Nat) : String := (c.parts.getD i default).fit
  let nameOf (i : Nat) : String := (c.parts.getD i default).name
  let mut reps : Array (Std.HashMap String Nat) := #[]
  for row in zones, z in zonesLit do
    let mut m : Std.HashMap String Nat := {}
    for i in row do
      match m.get? (fitOf i) with
      | some j =>
        if j != i then
          bad := bad.push s!"in \"{z.name}\", \"{nameOf j}\" and \"{nameOf i}\" have the same \
            fit ({fitOf i}): one can go in the other's place. Fix: give one of them a \
            different coding, pin count or shape"
      | none => m := m.insert (fitOf i) i
    reps := reps.push m
  unless bad.isEmpty do
    let more := if bad.size > mixShown then s!" (and {bad.size - mixShown} more)" else ""
    throw s!"{"; ".intercalate (bad.toList.take mixShown)}{more}"
  let key : Fin n → String := fun i => fitOf i
  let way : Fin n → MixUps.Way := fun i => ways.getD i .any
  let zs : Array (Array (Fin n)) := zones.map (·.map toFin)
  let rep : Nat → String → Fin n := fun z k => toFin (((reps.getD z {}).get? k).getD 0)
  if h : MixUps.Check key way zs rep then
    let zText := if zonesLit.size = 1 then "" else s!" in {zonesLit.size} zones"
    pure ⟨n, key, way, zs, rep, h, s!"{n} parts{zText}: none fits another's place, and none \
      can go in the wrong way round"⟩
  else throw "mix-ups: the check does not close (a problem in the checker: please report)"

/-- `verifyMixUps` of a certificate's JSON value. -/
def verifyMixUpsOfJson (j : Json) : Except String VerifiedMixUps := do
  let c ← fromJson? (α := MixUpsLit) j
  verifyMixUps c

/-- Parse a JSON string and `verifyMixUps` it. -/
def verifyMixUpsJson (s : String) : Except String VerifiedMixUps := do
  let j ← Json.parse s
  verifyMixUpsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeMixUps

open Englib.Run Englib.Cert

/-- Checks `mix-ups` certificates. -/
def checkMixUps : KindCheck := .json fun j => do
  let V ← verifyMixUpsOfJson j
  pure ("no-mix-ups", s!"  ({V.text}; ",
    ["each fit key really keeps other parts out", "the zones list every part within reach"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mix-ups", check := checkMixUps }]

end Englib.Cert.Kinds.PracticeMixUps
