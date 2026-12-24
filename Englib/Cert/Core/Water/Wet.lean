/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Water.Wet.Defs

/-!
# Wet steam certificates (JSON)

A `wet-steam` certificate claims the enthalpy of wet steam at a temperature and a dryness, within an
absolute tolerance.

```json
{ "kind": "wet-steam", "temperature": {}, "dryness": {}, "enthalpy": {}, "tolerance": {} }
```

Units: K, kJ/kg; the dryness is the share of steam by mass, from 0 (boiling water) to 1 (dry steam).

## Main definitions

* `Cert.WetSteamLit`, `Cert.VerifiedWetSteam`, `Cert.verifyWetSteamJson`.
* `Cert.wetHints`: rational bounds of the saturation pressure, found by halving. They are only
  hints: `IF97.Wet.Box` decides.

## Main statements

* `Cert.VerifiedWetSteam.close`: what is proved.

## Tags

certificate, JSON, wet steam, IAPWS-IF97
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Bounds `(lo, hi)` of the fourth root of the saturation pressure at `T`, by `n` halvings. -/
def satRoot (T : Rat) : Nat → Rat × Rat
  | 0 => (0, 3)
  | n + 1 =>
    let (lo, hi) := satRoot T n
    let mid := (lo + hi) / 2
    if decide (IF97.Wet.Above T mid) then (lo, mid) else (mid, hi)

/-- Hints `(lo, hi, pc, w)` for `IF97.Wet.Box`: `pc` is a short decimal near the saturation
pressure and `w` a short decimal bound of the distance. -/
def wetHints (T : Rat) : Rat × Rat × Rat × Rat :=
  let (lo, hi) := satRoot T 60
  let pc : Rat := (lo ^ 4 * 10 ^ 15).floor / 10 ^ 15
  let d := max (pc - lo ^ 4) (hi ^ 4 - pc)
  let w : Rat := ((d * 10 ^ 18).ceil + 1) / 10 ^ 18
  (lo, hi, pc, w)

/-- Raw (untrusted) certificate. -/
structure WetSteamLit where
  /-- Must be `"wet-steam"`. -/
  kind : String
  /-- Temperature, K. -/
  temperature : RatLit
  /-- Dryness, from 0 to 1. -/
  dryness : RatLit
  /-- Claimed enthalpy, kJ/kg. -/
  enthalpy : RatLit
  /-- Absolute tolerance, kJ/kg. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified wet steam certificate. -/
structure VerifiedWetSteam where
  /-- Temperature. -/
  T : Rat
  /-- Dryness. -/
  x : Rat
  /-- Claimed enthalpy. -/
  h : Rat
  /-- Tolerance. -/
  tol : Rat
  /-- Hints. -/
  lo : Rat
  /-- Hints. -/
  hi : Rat
  /-- Hints. -/
  pc : Rat
  /-- Hints. -/
  w : Rat
  /-- **Proof** that the bounds hold. -/
  box : IF97.Wet.Box T x lo hi pc w
  /-- **Proof** that the claim is close to the bounds. -/
  ok : (h - IF97.Wet.center T x pc).abs + IF97.Wet.errQ T x pc w ≤ tol

/-- Validate a raw `wet-steam` certificate. -/
def verifyWetSteam (c : WetSteamLit) : Except String VerifiedWetSteam := do
  unless c.kind = "wet-steam" do throw s!"kind: expected \"wet-steam\", got \"{c.kind}\""
  checkVector "data" #[c.temperature, c.dryness, c.enthalpy, c.tolerance] 4
  let T := c.temperature.toRat
  let x := c.dryness.toRat
  let h := c.enthalpy.toRat
  let tol := c.tolerance.toRat
  let (lo, hi, pc, w) := wetHints T
  if hb : IF97.Wet.Box T x lo hi pc w then
    if hk : (h - IF97.Wet.center T x pc).abs + IF97.Wet.errQ T x pc w ≤ tol then
      pure ⟨T, x, h, tol, lo, hi, pc, w, hb, hk⟩
    else
      let c := IF97.Wet.center T x pc
      throw s!"enthalpy: IAPWS-IF97 gives between {c.floor} and {c.ceil} kJ/kg, not within \
        the tolerance"
  else
    unless decide (0 ≤ x ∧ x ≤ 1) do throw "dryness: must be between 0 and 1"
    throw "temperature: wet steam is covered from 273.15 K to 623.15 K only"

/-- `verifyWetSteam` of a certificate's JSON value. -/
def verifyWetSteamOfJson (j : Json) : Except String VerifiedWetSteam := do
  let c ← fromJson? (α := WetSteamLit) j
  verifyWetSteam c

/-- Parse a JSON string and `verifyWetSteam` it. -/
def verifyWetSteamJson (s : String) : Except String VerifiedWetSteam := do
  let j ← Json.parse s
  verifyWetSteamOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreWaterWet

open Englib.Run Englib.Cert

/-- Checks `wet-steam` certificates. -/
def checkWetSteam : KindCheck := .json fun j => do
  let V ← verifyWetSteamOfJson j
  pure ("iapws-if97",
    s!"  (wet steam at {V.T} K, dryness {V.x}; ",
    ["the measured temperature and dryness"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "wet-steam", check := checkWetSteam }]

end Englib.Cert.Kinds.CoreWaterWet
