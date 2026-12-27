/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Machine.Fasteners.Defs

/-!
# Bolt certificates (JSON)

A `bolts` certificate claims that a group of standard bolts, pulled along their axis, holds a
load: the load is at most the number of bolts times the stress area times the yield strength,
divided by a safety factor. The bolts are named as they are bought.

```json
{ "kind": "bolts", "thread": "M12", "class": "8.8", "count": 4,
  "load": {}, "safetyFactor": {}, "rule": "the rule that sets the safety factor" }
```

Units: N for the load. `thread` and `class` must be in Englib's catalogs (`Fasteners.threads`,
`Fasteners.classes`).

## Main definitions

* `Cert.BoltsLit`, `Cert.VerifiedBolts`, `Cert.verifyBoltsJson`.

## Main statements

* `Cert.VerifiedBolts.holds` (in `Englib.Cert.Mechanical.Machine.Bolts.Meaning`): the load is at
  most `n π/4 (d − 0.9382 P)² Re / γ`.

## Implementation notes

Tension only, shared equally: no shear, bending, prying or fatigue, and no check of the nut or
the threads in the part.

## Tags

certificate, JSON, bolt, screw, tension, catalog
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BoltsLit where
  /-- Must be `"bolts"`. -/
  kind : String
  /-- The thread, as sold: `M12`, `M12x1.25`. -/
  thread : String
  /-- The property class: `8.8`. -/
  «class» : String
  /-- How many bolts share the load. -/
  count : Nat
  /-- The pull along the bolts (N). -/
  load : RatLit
  /-- The safety factor on the yield strength (from the rule followed). -/
  safetyFactor : RatLit
  /-- The rule that sets the safety factor (for the report). -/
  rule : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified bolt certificate. -/
structure VerifiedBolts where
  /-- Thread name and data. -/
  threadName : String
  /-- The thread. -/
  thread : Fasteners.Thread
  /-- It is in the catalog. -/
  threadIn : (threadName, thread) ∈ Fasteners.threads.items
  /-- Class name. -/
  className : String
  /-- The class. -/
  cls : Fasteners.PropertyClass
  /-- It is in the catalog. -/
  classIn : (className, cls) ∈ Fasteners.classes.items
  /-- Number of bolts. -/
  count : Nat
  /-- The load (N). -/
  load : Rat
  /-- The safety factor. -/
  γ : Rat
  /-- The safety factor is positive. -/
  γpos : 0 < γ
  /-- **Proof**: the load is within the capacity. -/
  ok : load ≤ Fasteners.tensionCapacity count thread cls γ
  /-- **Proof** that the load is possible: a load that pulls on the bolts is not negative. -/
  possible : Possible [("load", load)]

/-- The coarse threads, smallest first. -/
@[macro_inline] def coarseThreads : List (String × Fasteners.Thread) :=
  Fasteners.threads.items.filter (·.2.coarse)

/-- The diameter in a thread name such as `M13` or `M13x1` (mm), if it reads as a number. -/
def threadDiameter? (s : String) : Option Rat :=
  let body := ((s.drop 1).toString.splitOn "x").headD ""
  match body.splitOn "." with
  | [w] => w.toNat?.map (·)
  | [w, f] => do
    let a ← w.toNat?
    let b ← f.toNat?
    pure ((a : Rat) + (b : Rat) / 10 ^ f.length)
  | _ => none

/-- The standard sizes next to a thread name that is not in the catalog, in words. -/
def nearThreads (s : String) : String :=
  match threadDiameter? s with
  | some d =>
    let below := (coarseThreads.filter (·.2.d < d)).getLast?.map (·.1)
    let above := (coarseThreads.find? (d < ·.2.d)).map (·.1)
    match below, above with
    | some b, some a => s!"the nearest standard sizes are {b} and {a}"
    | some b, none => s!"the largest standard size is {b}"
    | none, some a => s!"the smallest standard size is {a}"
    | none, none => ""
  | none => "write it like M12 or M12x1.25"

/-- Fixes for bolts that are too weak, in words: a larger thread (same class and count), a
stronger class (same thread and count), or more bolts (same thread and class). -/
def boltFixes (t : String × Fasteners.Thread) (c : String × Fasteners.PropertyClass) (n : Nat)
    (load γ : Rat) : String :=
  let cap (n : Nat) (t : Fasteners.Thread) (c : Fasteners.PropertyClass) :=
    Fasteners.tensionCapacity n t c γ
  let bigger := (coarseThreads.filter (·.2.firstChoice)).find? fun u =>
    t.2.d < u.2.d && decide (load ≤ cap n u.2 c.2)
  let stronger := Fasteners.classes.items.find? fun k =>
    c.2.yield < k.2.yield && decide (load ≤ cap n t.2 k.2)
  let per := cap 1 t.2 c.2
  let more := if per ≤ 0 then none else some ((load / per).ceil.toNat)
  let opts := [bigger.map fun u => s!"{n} × {u.1} class {c.1}",
    stronger.map fun k => s!"{n} × {t.1} class {k.1}",
    more.map fun m => s!"{m} × {t.1} class {c.1}"].filterMap id
  if opts.isEmpty then "" else s!". Fix: {" or ".intercalate opts}"

/-- Validate a raw `bolts` certificate. -/
def verifyBolts (c : BoltsLit) : Except String VerifiedBolts := do
  unless c.kind = "bolts" do throw s!"kind: expected \"bolts\", got \"{c.kind}\""
  checkVector "data" #[c.load, c.safetyFactor] 2
  match ht : Fasteners.threads.find? c.thread, hk : Fasteners.classes.find? c.«class» with
  | none, _ =>
    throw s!"thread: \"{c.thread}\" is not a standard metric thread; {nearThreads c.thread}"
  | _, none =>
    throw s!"class: \"{c.«class»}\" is not a property class in the catalog \
      ({", ".intercalate Fasteners.classes.names})"
  | some t, some k =>
    if c.count = 0 then throw "count: give at least one bolt"
    let load := c.load.toRat
    let γ := c.safetyFactor.toRat
    let hs ← possible? [("load", load)]
    if hγ : 0 < γ then
      if h : load ≤ Fasteners.tensionCapacity c.count t k γ then
        pure ⟨c.thread, t, Catalog.mem_of_find? ht, c.«class», k, Catalog.mem_of_find? hk,
          c.count, load, γ, hγ, h, hs.down⟩
      else
        let cap := Fasteners.tensionCapacity c.count t k γ
        throw s!"{c.count} × {c.thread} class {c.«class»} hold {showShort (roundSig cap false)} \
          N (safety factor {showShort γ} included), less than the {showShort load} N load\
          {beyondText load cap}{boltFixes (c.thread, t) (c.«class», k) c.count load γ}"
    else throw "safetyFactor: must be positive"

/-- The share of the capacity used, and a smaller thread that would also do, in words. -/
def boltsAdvice (V : VerifiedBolts) : String :=
  let cap := Fasteners.tensionCapacity V.count V.thread V.cls V.γ
  let smaller := (coarseThreads.filter (·.2.firstChoice)).find? fun u =>
    u.2.d < V.thread.d && decide (V.load ≤ Fasteners.tensionCapacity V.count u.2 V.cls V.γ)
  let lighter := match smaller with
    | some u => s!"; a smaller choice that also holds: {V.count} × {u.1} class {V.className}"
    | none => ""
  s!"{V.count} × {V.threadName} class {V.className} hold {showShort (roundSig cap false)} N; \
    the load uses {showShort (roundSig (V.load / cap * 100) true)}%{lighter}"

/-- `verifyBolts` of a certificate's JSON value. -/
def verifyBoltsOfJson (j : Json) : Except String VerifiedBolts := do
  let c ← fromJson? (α := BoltsLit) j
  verifyBolts c

/-- Parse a JSON string and `verifyBolts` it. -/
def verifyBoltsJson (s : String) : Except String VerifiedBolts := do
  let j ← Json.parse s
  verifyBoltsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalMachineBolts

open Englib.Run Englib.Cert

/-- Checks `bolts` certificates. -/
def checkBolts : KindCheck := .json fun j => do
  let V ← verifyBoltsOfJson j
  pure ("bolts-hold", s!"  ({boltsAdvice V}; ",
    ["the bolts bought match their catalog size and class", "tension only, shared equally",
      "the safety factor from the rule followed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "bolts", check := checkBolts }]

end Englib.Cert.Kinds.MechanicalMachineBolts
