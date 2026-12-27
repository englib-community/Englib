/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.Fermenter.Defs

/-!
# Fermenter productivity certificates (JSON)

A `fermenter-productivity` certificate claims that a batch fermenter makes at least a given amount
of product per time, counting the turnaround between batches (emptying, cleaning, sterilising,
filling), and so with any shorter turnaround (`Englib.IndustrialBiotech.Fermenter`): the
productivity is `P / (t + t₀)`.

```json
{ "kind": "fermenter-productivity", "product": {...}, "batchTime": {...}, "turnaround": {...},
  "minProductivity": {...} }
```

Units: kg (or g/L) of product per batch, h, h, product per h.

## Main definitions

* `Cert.FermenterLit`, `Cert.VerifiedFermenter`, `Cert.verifyFermenterJson`.

## Main statements

* `Cert.VerifiedFermenter.productivity_ge` (in `Englib.Cert.IndustrialBiotech.Fermenter.Meaning`):
  **the productivity is at least the claim**, with
  this turnaround and any shorter one.

## Tags

certificate, JSON, fermenter, batch, productivity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FermenterLit where
  /-- Must be `"fermenter-productivity"`. -/
  kind : String
  /-- Product per batch. -/
  product : RatLit
  /-- Time of a batch (h). -/
  batchTime : RatLit
  /-- Turnaround between batches (h). -/
  turnaround : RatLit
  /-- Smallest productivity claimed. -/
  minProductivity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the productivity at least the claim. -/
def FermenterCheck (P t t0 r : Rat) : Prop :=
  0 ≤ P ∧ 0 < t + t0 ∧ r ≤ Fermenter.productivityQ P t t0

instance (P t t0 r : Rat) : Decidable (FermenterCheck P t t0 r) := by
  unfold FermenterCheck; infer_instance

/-- A verified `fermenter-productivity` certificate. -/
structure VerifiedFermenter where
  /-- Product per batch. -/
  P : Rat
  /-- Time of a batch (h). -/
  t : Rat
  /-- Turnaround between batches (h). -/
  t0 : Rat
  /-- Smallest productivity claimed. -/
  r : Rat
  /-- **Proof** of the check. -/
  ok : FermenterCheck P t t0 r
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("batchTime", t), ("turnaround", t0)]

/-- Validate a raw `fermenter-productivity` certificate. -/
def verifyFermenter (c : FermenterLit) : Except String VerifiedFermenter := do
  unless c.kind = "fermenter-productivity" do
    throw s!"kind: expected \"fermenter-productivity\", got \"{c.kind}\""
  checkVector "data" #[c.product, c.batchTime, c.turnaround, c.minProductivity] 4
  let P := c.product.toRat
  let t := c.batchTime.toRat
  let t0 := c.turnaround.toRat
  let r := c.minProductivity.toRat
  let hs ← possible? [("batchTime", t), ("turnaround", t0)]
  if h : FermenterCheck P t t0 r then
    pure ⟨P, t, t0, r, h, hs.down⟩
  else
    unless decide (0 ≤ P) do throw "product: must not be negative"
    unless decide (0 < t + t0) do throw "batchTime, turnaround: the cycle must take some time"
    let got := Fermenter.productivityQ P t t0
    throw s!"productivity: {showShort got} per hour, less than the {showShort r} claimed\
      {beyondText got r}. A cycle of at most {showShort (P / r)} h reaches it"

/-- `verifyFermenter` of a certificate's JSON value. -/
def verifyFermenterOfJson (j : Json) : Except String VerifiedFermenter := do
  let c ← fromJson? (α := FermenterLit) j
  verifyFermenter c

/-- Parse a JSON string and `verifyFermenter` it. -/
def verifyFermenterJson (s : String) : Except String VerifiedFermenter := do
  let j ← Json.parse s
  verifyFermenterOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechFermenter

open Englib.Run Englib.Cert

/-- Checks `fermenter-productivity` certificates. -/
def checkFermenter : KindCheck := .json fun j => do
  let V ← verifyFermenterOfJson j
  pure ("productivity-ok",
    s!"  ({showShort (Fermenter.productivityQ V.P V.t V.t0)} per hour; ",
    ["every batch the same: product and times as given",
      "downstream losses not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fermenter-productivity", check := checkFermenter }]

end Englib.Cert.Kinds.IndustrialBiotechFermenter
