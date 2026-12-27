/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.FibreLink.Defs

/-!
# Fibre link certificates (JSON)

A `fibre` certificate claims that the light reaching the receiver of an optical fibre link is
strong enough, with a safety margin.

```json
{ "kind": "fibre", "power": {}, "attenuation": {}, "length": {}, "losses": {},
  "sensitivity": {}, "margin": {} }
```

Units: dBm, dB/km, km, dB, dBm, dB. `losses` is the total loss of splices and connectors.

## Main definitions

* `Cert.FibreLit`, `Cert.VerifiedFibre`, `Cert.verifyFibreJson`.

## Main statements

* `Cert.VerifiedFibre.works` (in `Englib.Cert.Communications.FibreLink.Meaning`): **the received
  power is at least the sensitivity plus the margin**,
  also for any shorter link.

## Tags

certificate, JSON, optical fibre, power budget
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FibreLit where
  /-- Must be `"fibre"`. -/
  kind : String
  /-- Power sent into the fibre (dBm). -/
  power : RatLit
  /-- Loss of the fibre (dB/km). -/
  attenuation : RatLit
  /-- Length (km). -/
  length : RatLit
  /-- Total loss of splices and connectors (dB). -/
  losses : RatLit
  /-- Weakest power the receiver can read (dBm). -/
  sensitivity : RatLit
  /-- Safety margin (dB). -/
  margin : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified fibre certificate. -/
structure VerifiedFibre where
  /-- Power sent. -/
  P : Rat
  /-- Attenuation. -/
  α : Rat
  /-- Length. -/
  L : Rat
  /-- Splice and connector losses. -/
  S : Rat
  /-- Sensitivity. -/
  s : Rat
  /-- Margin. -/
  m : Rat
  /-- **Proof** of the check. -/
  ok : 0 < α ∧ s + m ≤ FibreLink.receivedQ P α L S
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("length", L), ("losses", S), ("margin", m)]

/-- Validate a raw `fibre` certificate. -/
def verifyFibre (c : FibreLit) : Except String VerifiedFibre := do
  unless c.kind = "fibre" do throw s!"kind: expected \"fibre\", got \"{c.kind}\""
  checkVector "data" #[c.power, c.attenuation, c.length, c.losses, c.sensitivity, c.margin] 6
  let P := c.power.toRat
  let α := c.attenuation.toRat
  let L := c.length.toRat
  let S := c.losses.toRat
  let s := c.sensitivity.toRat
  let m := c.margin.toRat
  let hs ← possible? [("length", L), ("losses", S), ("margin", m)]
  if h : 0 < α ∧ s + m ≤ FibreLink.receivedQ P α L S then pure ⟨P, α, L, S, s, m, h, hs.down⟩
  else
    unless decide (0 < α) do throw "attenuation: must be positive"
    throw s!"the receiver gets {showDec (FibreLink.receivedQ P α L S) 2} dBm, below \
      {showDec (s + m) 2} dBm (sensitivity plus margin); the longest link is \
      {showDec (FibreLink.maxLengthQ P α S s m) 2} km"

/-- `verifyFibre` of a certificate's JSON value. -/
def verifyFibreOfJson (j : Json) : Except String VerifiedFibre := do
  let c ← fromJson? (α := FibreLit) j
  verifyFibre c

/-- Parse a JSON string and `verifyFibre` it. -/
def verifyFibreJson (s : String) : Except String VerifiedFibre := do
  let j ← Json.parse s
  verifyFibreOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsFibreLink

open Englib.Run Englib.Cert

/-- Checks `fibre` certificates. -/
def checkFibre : KindCheck := .json fun j => do
  let V ← verifyFibreOfJson j
  pure ("link-works",
    s!"  ({V.L} km; ",
    ["measured losses", "datasheet of the receiver"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fibre", check := checkFibre }]

end Englib.Cert.Kinds.CommunicationsFibreLink
