/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Machine.Bearing.Defs

/-!
# Bearing certificates (JSON)

A `bearing` certificate claims that a rolling bearing survives a duty made of several loads, each
for a number of turns: the share of its rated life used (`Bearing.damage`) is at most a limit,
usually 1.

```json
{ "kind": "bearing", "rating": {}, "exponent": 3, "turns": [], "load": [], "maxDamage": {} }
```

Units: `rating` and `load` in the same unit (kN); `turns` in the unit of the rated life (millions
of turns). The exponent is 3 for ball bearings and is often taken as 10/3 for rollers, which this
check does not support (whole exponents only). The rated life is statistical: some bearings fail
earlier.

## Main definitions

* `Cert.BearingLit`, `Cert.VerifiedBearing`, `Cert.verifyBearingJson`.

## Main statements

* `Cert.VerifiedBearing.within` (in `Englib.Cert.Mechanical.Machine.Bearing.Meaning`): **the share
  of the life used is at most the limit**, also for any smaller loads.

## Tags

certificate, JSON, rolling bearing, life, duty cycle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BearingLit where
  /-- Must be `"bearing"`. -/
  kind : String
  /-- Dynamic load rating `C`. -/
  rating : RatLit
  /-- Life exponent (3 for balls). -/
  exponent : Nat
  /-- Turns at each load (millions). -/
  turns : Array RatLit
  /-- Each load. -/
  load : Array RatLit
  /-- Largest share of the life used (usually 1). -/
  maxDamage : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive rating and loads, turns not negative, damage within the limit. -/
def BearingOk {n : Nat} (C : Rat) (p : Nat) (N P : Fin n → Rat) (D : Rat) : Prop :=
  0 < C ∧ (∀ i, 0 ≤ N i ∧ 0 < P i) ∧ Bearing.damageQ C p N P ≤ D

instance {n : Nat} (C : Rat) (p : Nat) (N P : Fin n → Rat) (D : Rat) :
    Decidable (BearingOk C p N P D) := by
  unfold BearingOk
  infer_instance

/-- A verified bearing certificate. -/
structure VerifiedBearing where
  /-- Number of loads. -/
  n : Nat
  /-- Rating. -/
  C : Rat
  /-- Exponent. -/
  p : Nat
  /-- Turns. -/
  N : Fin n → Rat
  /-- Loads. -/
  P : Fin n → Rat
  /-- Limit. -/
  D : Rat
  /-- **Proof** of the check. -/
  ok : BearingOk C p N P D

/-- Validate a raw `bearing` certificate. -/
def verifyBearing (c : BearingLit) : Except String VerifiedBearing := do
  unless c.kind = "bearing" do throw s!"kind: expected \"bearing\", got \"{c.kind}\""
  let n := c.load.size
  if n = 0 then throw "load: no load given"
  checkVector "turns" c.turns n
  checkVector "load" c.load n
  checkVector "data" #[c.rating, c.maxDamage] 2
  let C := c.rating.toRat
  let p := c.exponent
  let D := c.maxDamage.toRat
  let N : Fin n → Rat := fun i => vecEntry c.turns i
  let P : Fin n → Rat := fun i => vecEntry c.load i
  if h : BearingOk C p N P D then pure ⟨n, C, p, N, P, D, h⟩
  else
    unless decide (0 < C) do throw "rating: must be positive"
    for i in List.finRange n do
      unless decide (0 ≤ N i ∧ 0 < P i) do
        throw s!"load {i.val + 1}: the turns must not be negative and the load must be positive"
    throw s!"the duty uses {showDec (100 * Bearing.damageQ C p N P) 1} % of the rated life, more \
      than {showDec (100 * D) 1} %"

/-- `verifyBearing` of a certificate's JSON value. -/
def verifyBearingOfJson (j : Json) : Except String VerifiedBearing := do
  let c ← fromJson? (α := BearingLit) j
  verifyBearing c

/-- Parse a JSON string and `verifyBearing` it. -/
def verifyBearingJson (s : String) : Except String VerifiedBearing := do
  let j ← Json.parse s
  verifyBearingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalMachineBearing

open Englib.Run Englib.Cert

/-- Checks `bearing` certificates. -/
def checkBearing : KindCheck := .json fun j => do
  let V ← verifyBearingOfJson j
  pure ("within-life",
    s!"  ({V.n} loads; ",
    ["catalogue rating", "measured duty"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "bearing", check := checkBearing }]

end Englib.Cert.Kinds.MechanicalMachineBearing
