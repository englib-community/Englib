/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Cable.VoltageDrop.Defs

/-!
# Cable certificates (JSON)

A `cables` certificate claims that every circuit of a list stays within its voltage-drop limit.

```json
{ "kind": "cables", "resistivity": [], "length": [], "current": [], "area": [], "maxDrop": [] }
```

Units: Ω mm²/m, m, A, mm², V. One entry per circuit (single phase, out and back).

## Main definitions

* `Cert.CablesLit`, `Cert.VerifiedCables`, `Cert.verifyCablesJson`.

## Main statements

* `Cert.VerifiedCables.within` (in `Englib.Cert.Electrical.Cable.VoltageDrop.Meaning`): **every
  circuit is within its limit**, also for any shorter length
  or smaller current.
* `Cert.VerifiedCables.area_ok` (in `Englib.Cert.Electrical.Cable.VoltageDrop.Meaning`): every
  section is at least the smallest one allowed.

## Tags

certificate, JSON, cable sizing, voltage drop
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CablesLit where
  /-- Must be `"cables"`. -/
  kind : String
  /-- Resistivity of each conductor at its working temperature (Ω mm²/m). -/
  resistivity : Array RatLit
  /-- Length of each circuit (m). -/
  length : Array RatLit
  /-- Largest current of each circuit (A). -/
  current : Array RatLit
  /-- Section of each conductor (mm²). -/
  area : Array RatLit
  /-- Largest drop allowed for each circuit (V). -/
  maxDrop : Array RatLit
  deriving FromJson, ToJson, Repr

/-- The check of one circuit. -/
def CircuitOk (ρ L I A U : Rat) : Prop := 0 ≤ ρ ∧ 0 < A ∧ VoltageDrop.dropQ ρ L I A ≤ U

instance (ρ L I A U : Rat) : Decidable (CircuitOk ρ L I A U) := by unfold CircuitOk; infer_instance

/-- A verified cables certificate. -/
structure VerifiedCables where
  /-- Number of circuits. -/
  n : Nat
  /-- Resistivities. -/
  ρ : Fin n → Rat
  /-- Lengths. -/
  L : Fin n → Rat
  /-- Currents. -/
  I : Fin n → Rat
  /-- Sections. -/
  A : Fin n → Rat
  /-- Limits. -/
  U : Fin n → Rat
  /-- **Proof** of the check. -/
  ok : ∀ i, CircuitOk (ρ i) (L i) (I i) (A i) (U i)
  /-- **Proof** that the inputs are possible: no length and no current is negative. -/
  possible : Possible (amountsOf "length" L ++ amountsOf "current" I)

/-- Validate a raw `cables` certificate. -/
def verifyCables (c : CablesLit) : Except String VerifiedCables := do
  unless c.kind = "cables" do throw s!"kind: expected \"cables\", got \"{c.kind}\""
  let n := c.length.size
  if n = 0 then throw "length: no circuit given"
  checkVector "resistivity" c.resistivity n
  checkVector "length" c.length n
  checkVector "current" c.current n
  checkVector "area" c.area n
  checkVector "maxDrop" c.maxDrop n
  let ρ : Fin n → Rat := fun i => vecEntry c.resistivity i
  let L : Fin n → Rat := fun i => vecEntry c.length i
  let I : Fin n → Rat := fun i => vecEntry c.current i
  let A : Fin n → Rat := fun i => vecEntry c.area i
  let U : Fin n → Rat := fun i => vecEntry c.maxDrop i
  let hs ← possible? (amountsOf "length" L ++ amountsOf "current" I)
  if h : ∀ i, CircuitOk (ρ i) (L i) (I i) (A i) (U i) then
    pure ⟨n, ρ, L, I, A, U, h, hs.down⟩
  else
    for i in List.finRange n do
      unless decide (0 ≤ ρ i ∧ 0 < A i) do
        throw s!"circuit {i.val + 1}: the resistivity must not be negative and the section must \
          be positive"
      unless decide (VoltageDrop.dropQ (ρ i) (L i) (I i) (A i) ≤ U i) do
        let need := VoltageDrop.minSectionQ (ρ i) (L i) (I i) (U i)
        let d := VoltageDrop.dropQ (ρ i) (L i) (I i) (A i)
        throw s!"circuit {i.val + 1}: the drop is {showDec d 2} V, \
          above the limit of {showDec (U i) 2} V; the section must be at least \
          {showDecUp need 2} mm²"
    throw "a circuit fails the check"

/-- `verifyCables` of a certificate's JSON value. -/
def verifyCablesOfJson (j : Json) : Except String VerifiedCables := do
  let c ← fromJson? (α := CablesLit) j
  verifyCables c

/-- Parse a JSON string and `verifyCables` it. -/
def verifyCablesJson (s : String) : Except String VerifiedCables := do
  let j ← Json.parse s
  verifyCablesOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalCableVoltageDrop

open Englib.Run Englib.Cert

/-- Checks `cables` certificates. -/
def checkCables : KindCheck := .json fun j => do
  let V ← verifyCablesOfJson j
  pure ("within-limit",
    s!"  ({V.n} circuits; ",
    ["resistivity at the working temperature", "lengths", "largest currents"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cables", check := checkCables }]

end Englib.Cert.Kinds.ElectricalCableVoltageDrop
