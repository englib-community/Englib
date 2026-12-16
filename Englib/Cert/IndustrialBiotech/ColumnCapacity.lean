/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.ColumnCapacity

/-!
# Chromatography column capacity certificates (JSON)

A `column-capacity` certificate claims that a chromatography column binds a mass of product per
cycle, and so does any larger column (`Englib.IndustrialBiotech.ColumnCapacity`): `f q V`.

```json
{ "kind": "column-capacity", "fraction": {...}, "capacity": {...}, "volume": {...}, "product":
  {...} }
```

Units: g/L, L, g.

## Main definitions

* `Cert.ColumnCapacityLit`, `Cert.VerifiedColumnCapacity`, `Cert.verifyColumnCapacityJson`.

## Main statements

* `Cert.VerifiedColumnCapacity.binds`: **the column binds the product of one cycle**.

## Tags

certificate, JSON, chromatography, binding capacity, purification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ColumnCapacityLit where
  /-- Must be `"column-capacity"`. -/
  kind : String
  /-- Fraction of the capacity used. -/
  fraction : RatLit
  /-- Dynamic binding capacity (g/L). -/
  capacity : RatLit
  /-- Column volume (L). -/
  volume : RatLit
  /-- Product per cycle (g). -/
  product : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `f q ≥ 0` and the product at most what the column binds. -/
def ColumnCapacityCheck (f q Vc m : ℚ) : Prop :=
  0 ≤ f * q ∧ m ≤ ColumnCapacity.load f q Vc

instance (f q Vc m : ℚ) : Decidable (ColumnCapacityCheck f q Vc m) := by
  unfold ColumnCapacityCheck; infer_instance

/-- A verified `column-capacity` certificate. -/
structure VerifiedColumnCapacity where
  /-- Fraction of the capacity used. -/
  f : ℚ
  /-- Dynamic binding capacity (g/L). -/
  q : ℚ
  /-- Column volume (L). -/
  Vc : ℚ
  /-- Product per cycle (g). -/
  m : ℚ
  /-- **Proof** of the check. -/
  ok : ColumnCapacityCheck f q Vc m

/-- **The column binds the product of one cycle**, and so does any larger column. -/
theorem VerifiedColumnCapacity.binds (V : VerifiedColumnCapacity) {Vc' : ℚ} (h : V.Vc ≤ Vc') :
    V.m ≤ ColumnCapacity.load V.f V.q Vc' :=
  V.ok.2.trans (ColumnCapacity.load_mono V.ok.1 h)

/-- Validate a raw `column-capacity` certificate. -/
def verifyColumnCapacity (cert : ColumnCapacityLit) : Except String VerifiedColumnCapacity := do
  unless cert.kind = "column-capacity" do
    throw s!"kind: expected \"column-capacity\", got \"{cert.kind}\""
  checkVector "data" #[cert.fraction, cert.capacity, cert.volume, cert.product] 4
  let f := cert.fraction.toRat
  let q := cert.capacity.toRat
  let Vc := cert.volume.toRat
  let m := cert.product.toRat
  if hok : ColumnCapacityCheck f q Vc m then
    pure ⟨f, q, Vc, m, hok⟩
  else
    unless decide (0 ≤ f * q) do throw "fraction, capacity: their product must not be negative"
    throw s!"capacity: {showShort (ColumnCapacity.load f q Vc)} g per cycle, less than the \
      {showShort m} g of product"

/-- Parse a JSON string and `verifyColumnCapacity` it. -/
def verifyColumnCapacityJson (s : String) : Except String VerifiedColumnCapacity := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ColumnCapacityLit) j
  verifyColumnCapacity cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechColumnCapacity

open Englib.Run Englib.Cert

/-- Checks `column-capacity` certificates. -/
def checkColumnCapacity : KindCheck := .simple fun contents => do
  let V ← verifyColumnCapacityJson contents
  pure ("binds",
    s!"  ({showShort (ColumnCapacity.load V.f V.q V.Vc)} g per cycle; ",
    ["the dynamic binding capacity at the residence time used",
      "resin ageing lowers the capacity over its life"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "column-capacity", check := checkColumnCapacity }]

end Englib.Cert.Kinds.IndustrialBiotechColumnCapacity
