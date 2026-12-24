/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Wheatstone.Defs

/-!
# Wheatstone bridge certificates (JSON)

A `wheatstone-bridge` certificate claims that the output of a Wheatstone bridge (a strain gauge or
a temperature sensor in a bridge) is between two values (`Englib.OtherEngineering.Wheatstone`):
`E (R₁ / (R₁ + R₂) − R₄ / (R₃ + R₄))`.

```json
{ "kind": "wheatstone-bridge", "supply": {...}, "r1": {...}, "r2": {...}, "r3": {...}, "r4":
  {...}, "minOutput": {...}, "maxOutput": {...} }
```

Units: V, Ω, V.

## Main definitions

* `Cert.WheatstoneLit`, `Cert.VerifiedWheatstone`, `Cert.verifyWheatstoneJson`.

## Main statements

* `Cert.VerifiedWheatstone.out_mem`: **the output is between the two values**.

## Tags

certificate, JSON, Wheatstone bridge, strain gauge, sensor
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WheatstoneLit where
  /-- Must be `"wheatstone-bridge"`. -/
  kind : String
  /-- Supply voltage (V). -/
  supply : RatLit
  /-- Resistance R₁ (Ω). -/
  r1 : RatLit
  /-- Resistance R₂ (Ω). -/
  r2 : RatLit
  /-- Resistance R₃ (Ω). -/
  r3 : RatLit
  /-- Resistance R₄ (Ω). -/
  r4 : RatLit
  /-- Smallest output claimed (V). -/
  minOutput : RatLit
  /-- Largest output claimed (V). -/
  maxOutput : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive resistances and the output between the two values. -/
def WheatstoneCheck (E R1 R2 R3 R4 lo hi : Rat) : Prop :=
  0 < R1 ∧ 0 < R2 ∧ 0 < R3 ∧ 0 < R4 ∧ lo ≤ Wheatstone.outQ E R1 R2 R3 R4 ∧
    Wheatstone.outQ E R1 R2 R3 R4 ≤ hi

instance (E R1 R2 R3 R4 lo hi : Rat) : Decidable (WheatstoneCheck E R1 R2 R3 R4 lo hi) := by
  unfold WheatstoneCheck; infer_instance

/-- A verified `wheatstone-bridge` certificate. -/
structure VerifiedWheatstone where
  /-- Supply voltage (V). -/
  E : Rat
  /-- Resistance R₁ (Ω). -/
  R1 : Rat
  /-- Resistance R₂ (Ω). -/
  R2 : Rat
  /-- Resistance R₃ (Ω). -/
  R3 : Rat
  /-- Resistance R₄ (Ω). -/
  R4 : Rat
  /-- Smallest output claimed (V). -/
  lo : Rat
  /-- Largest output claimed (V). -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : WheatstoneCheck E R1 R2 R3 R4 lo hi

/-- **The output is between the two values.** -/
theorem VerifiedWheatstone.out_mem (V : VerifiedWheatstone) :
    V.lo ≤ Wheatstone.outQ V.E V.R1 V.R2 V.R3 V.R4 ∧
      Wheatstone.outQ V.E V.R1 V.R2 V.R3 V.R4 ≤ V.hi :=
  V.ok.2.2.2.2

/-- Validate a raw `wheatstone-bridge` certificate. -/
def verifyWheatstone (c : WheatstoneLit) : Except String VerifiedWheatstone := do
  unless c.kind = "wheatstone-bridge" do
    throw s!"kind: expected \"wheatstone-bridge\", got \"{c.kind}\""
  checkVector "data" #[c.supply, c.r1, c.r2, c.r3, c.r4, c.minOutput, c.maxOutput] 7
  let E := c.supply.toRat
  let R1 := c.r1.toRat
  let R2 := c.r2.toRat
  let R3 := c.r3.toRat
  let R4 := c.r4.toRat
  let lo := c.minOutput.toRat
  let hi := c.maxOutput.toRat
  if h : WheatstoneCheck E R1 R2 R3 R4 lo hi then
    pure ⟨E, R1, R2, R3, R4, lo, hi, h⟩
  else
    unless decide (0 < R1 ∧ 0 < R2 ∧ 0 < R3 ∧ 0 < R4) do
      throw "r1, r2, r3, r4: must be positive"
    let got := Wheatstone.outQ E R1 R2 R3 R4
    throw s!"output: {showShort (got * 1000)} mV, outside {showShort (lo * 1000)} to \
      {showShort (hi * 1000)} mV. The bridge is balanced when R1 R3 = R2 R4"

/-- `verifyWheatstone` of a certificate's JSON value. -/
def verifyWheatstoneOfJson (j : Json) : Except String VerifiedWheatstone := do
  let c ← fromJson? (α := WheatstoneLit) j
  verifyWheatstone c

/-- Parse a JSON string and `verifyWheatstone` it. -/
def verifyWheatstoneJson (s : String) : Except String VerifiedWheatstone := do
  let j ← Json.parse s
  verifyWheatstoneOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringWheatstone

open Englib.Run Englib.Cert

/-- Checks `wheatstone-bridge` certificates. -/
def checkWheatstone : KindCheck := .json fun j => do
  let V ← verifyWheatstoneOfJson j
  pure ("output-in-range",
    s!"  ({showShort (Wheatstone.outQ V.E V.R1 V.R2 V.R3 V.R4 * 1000)} mV; ",
    ["an ideal voltmeter drawing no current; leads of no resistance",
      "the resistances at the temperature of use"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "wheatstone-bridge", check := checkWheatstone }]

end Englib.Cert.Kinds.OtherEngineeringWheatstone
