/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.Bragg.Defs

/-!
# Bragg mirror certificates (JSON)

A `bragg` certificate claims that every layer of a mirror is a quarter-wave layer for a design
wavelength: thickness `w / (4 n)`, so that its optical thickness `n × thickness` is `w / 4`.

```json
{ "kind": "bragg", "wavelength": {}, "index": [], "thickness": [] }
```

Units: nm for the wavelength and the thicknesses; the refractive indices at that wavelength.

## Main definitions

* `Cert.BraggLit`, `Cert.VerifiedBragg`, `Cert.verifyBraggJson`.

## Main statements

* `Cert.VerifiedBragg.quarter_wave` (in `Englib.Cert.Nanotechnology.Bragg.Meaning`): **every layer
  has optical thickness `w / 4`**.

## Tags

certificate, JSON, Bragg mirror, thin film, quarter wave
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BraggLit where
  /-- Must be `"bragg"`. -/
  kind : String
  /-- Design wavelength (nm). -/
  wavelength : RatLit
  /-- Refractive index of each layer. -/
  index : Array RatLit
  /-- Thickness of each layer (nm). -/
  thickness : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified Bragg mirror certificate. -/
structure VerifiedBragg where
  /-- Number of layers. -/
  k : Nat
  /-- Wavelength. -/
  w : Rat
  /-- Indices. -/
  n : Fin k → Rat
  /-- Thicknesses. -/
  t : Fin k → Rat
  /-- **Proof** of the check. -/
  ok : 0 < w ∧ ∀ i, 0 < n i ∧ t i = Bragg.thicknessQ w (n i)

/-- Validate a raw `bragg` certificate. -/
def verifyBragg (c : BraggLit) : Except String VerifiedBragg := do
  unless c.kind = "bragg" do throw s!"kind: expected \"bragg\", got \"{c.kind}\""
  let k := c.index.size
  if k = 0 then throw "index: no layer given"
  checkVector "wavelength" #[c.wavelength] 1
  checkVector "index" c.index k
  checkVector "thickness" c.thickness k
  let w := c.wavelength.toRat
  let n : Fin k → Rat := fun i => vecEntry c.index i
  let t : Fin k → Rat := fun i => vecEntry c.thickness i
  if h : 0 < w ∧ ∀ i, 0 < n i ∧ t i = Bragg.thicknessQ w (n i) then pure ⟨k, w, n, t, h⟩
  else
    unless decide (0 < w) do throw "wavelength: must be positive"
    for i in List.finRange k do
      unless decide (0 < n i) do throw s!"layer {i.val + 1}: the index must be positive"
      unless decide (t i = Bragg.thicknessQ w (n i)) do
        throw s!"layer {i.val + 1}: thickness {showDec (t i) 3} nm, a quarter wave is {
          showDec (Bragg.thicknessQ w (n i)) 3} nm"
    throw "a layer fails the check"

/-- `verifyBragg` of a certificate's JSON value. -/
def verifyBraggOfJson (j : Json) : Except String VerifiedBragg := do
  let c ← fromJson? (α := BraggLit) j
  verifyBragg c

/-- Parse a JSON string and `verifyBragg` it. -/
def verifyBraggJson (s : String) : Except String VerifiedBragg := do
  let j ← Json.parse s
  verifyBraggOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyBragg

open Englib.Run Englib.Cert

/-- Checks `bragg` certificates. -/
def checkBragg : KindCheck := .json fun j => do
  let V ← verifyBraggOfJson j
  pure ("quarter-wave",
    s!"  ({V.k} layers; ",
    ["refractive indices measured at the wavelength"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "bragg", check := checkBragg }]

end Englib.Cert.Kinds.NanotechnologyBragg
