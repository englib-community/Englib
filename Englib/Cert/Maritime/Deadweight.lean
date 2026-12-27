/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Deadweight.Defs

/-!
# Deadweight certificates (JSON)

A `deadweight` certificate claims that a cargo fits: lightship, consumables and cargo together
weigh at most the displacement at the load line.

```json
{ "kind": "deadweight", "displacement": {}, "lightship": {}, "consumables": {}, "cargo": {} }
```

Units: t. The displacement at the load line comes from the hydrostatic tables.

## Main definitions

* `Cert.DeadweightLit`, `Cert.VerifiedDeadweight`, `Cert.verifyDeadweightJson`.

## Main statements

* `Cert.VerifiedDeadweight.fits` (in `Englib.Cert.Maritime.Deadweight.Meaning`): **`L + w + x ≤
  Δ`**.

## Tags

certificate, JSON, deadweight, cargo
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DeadweightLit where
  /-- Must be `"deadweight"`. -/
  kind : String
  /-- Displacement at the load line (t). -/
  displacement : RatLit
  /-- Lightship (t). -/
  lightship : RatLit
  /-- Fuel, water, stores and crew (t). -/
  consumables : RatLit
  /-- Cargo (t). -/
  cargo : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `deadweight` certificate. -/
structure VerifiedDeadweight where
  /-- Displacement at the load line (t). -/
  Δ : Rat
  /-- Lightship (t). -/
  L : Rat
  /-- Fuel, water, stores and crew (t). -/
  w : Rat
  /-- Cargo (t). -/
  x : Rat
  /-- **Proof** of the check. -/
  ok : x ≤ Deadweight.cargoQ Δ L w
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("lightship", L), ("consumables", w), ("cargo", x)]

/-- The cargo the ship can take as a function of displacement, lightship and consumables, and
those inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def deadweightModel (Δ L w : Rat) : (Array Rat → Rat) × Array (String × Rat) :=
  (fun xs => Deadweight.cargoQ (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0),
    #[("displacement", Δ), ("lightship", L), ("consumables", w)])

/-- Validate a raw `deadweight` certificate. -/
def verifyDeadweight (c : DeadweightLit) : Except String VerifiedDeadweight := do
  unless c.kind = "deadweight" do throw s!"kind: expected \"deadweight\", got \"{c.kind}\""
  checkVector "data" #[c.displacement, c.lightship, c.consumables, c.cargo] 4
  let Δ := c.displacement.toRat
  let L := c.lightship.toRat
  let w := c.consumables.toRat
  let x := c.cargo.toRat
  let hs ← possible? [("lightship", L), ("consumables", w), ("cargo", x)]
  if h : x ≤ Deadweight.cargoQ Δ L w then
    pure ⟨Δ, L, w, x, h, hs.down⟩
  else
    let (f, xs) := deadweightModel Δ L w
    throw s!"the cargo is {showDec x 1} t, but the ship can take only \
      {showDec (Deadweight.cargoQ Δ L w) 1} t: carry at most that much.\
      {adviseFail f xs x false}"

/-- `verifyDeadweight` of a certificate's JSON value. -/
def verifyDeadweightOfJson (j : Json) : Except String VerifiedDeadweight := do
  let c ← fromJson? (α := DeadweightLit) j
  verifyDeadweight c

/-- Parse a JSON string and `verifyDeadweight` it. -/
def verifyDeadweightJson (s : String) : Except String VerifiedDeadweight := do
  let j ← Json.parse s
  verifyDeadweightOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeDeadweight

open Englib.Run Englib.Cert

/-- Checks `deadweight` certificates. -/
def checkDeadweight : KindCheck := .json fun j => do
  let V ← verifyDeadweightOfJson j
  pure ("cargo-fits",
    s!"  ({showShort V.x} t of cargo; {(fun (f, xs) => adviseOk f xs V.x false
      "cargo the ship can take") (deadweightModel V.Δ V.L V.w)}; ",
    ["displacement from the hydrostatic tables", "lightship from the inclining test"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "deadweight", check := checkDeadweight }]

end Englib.Cert.Kinds.MaritimeDeadweight
