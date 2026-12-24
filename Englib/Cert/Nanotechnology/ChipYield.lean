/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Chip yield certificates (JSON)

A `chip-yield` certificate claims that at least a given share of the dies on a wafer have no
defect (`Englib.Nanotechnology.ChipYield`, Poisson model): with `D` defects per area at random,
a die of area `A` is free of them with the probability `e^(−D A)`.

```json
{ "kind": "chip-yield", "density": {...}, "area": {...}, "minYield": {...} }
```

Units: defects per cm², cm², a fraction.

## Main definitions

* `Cert.ChipYieldLit`, `Cert.VerifiedChipYield`, `Cert.verifyChipYieldJson`.

## Main statements

* `Cert.VerifiedChipYield.yield_ge` (in `Englib.Cert.Nanotechnology.ChipYield.Meaning`): **the yield
  is at least the claim**, for this die and any
  smaller one.

## Tags

certificate, JSON, yield, defect density, wafer
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ChipYieldLit where
  /-- Must be `"chip-yield"`. -/
  kind : String
  /-- Defect density (per cm²). -/
  density : RatLit
  /-- Area of a die (cm²). -/
  area : RatLit
  /-- Smallest yield claimed. -/
  minYield : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and a rational lower bound of `e^(−D A)` at least the claim. -/
def ChipYieldCheck (D A Y : Rat) : Prop :=
  0 ≤ D ∧ 0 ≤ A ∧ Y ≤ ExpBounds.expLoQ (-(D * A))

instance (D A Y : Rat) : Decidable (ChipYieldCheck D A Y) := by
  unfold ChipYieldCheck; infer_instance

/-- A verified `chip-yield` certificate. -/
structure VerifiedChipYield where
  /-- Defect density (per cm²). -/
  D : Rat
  /-- Area of a die (cm²). -/
  A : Rat
  /-- Smallest yield claimed. -/
  Y : Rat
  /-- **Proof** of the check. -/
  ok : ChipYieldCheck D A Y

/-- Validate a raw `chip-yield` certificate. -/
def verifyChipYield (c : ChipYieldLit) : Except String VerifiedChipYield := do
  unless c.kind = "chip-yield" do
    throw s!"kind: expected \"chip-yield\", got \"{c.kind}\""
  checkVector "data" #[c.density, c.area, c.minYield] 3
  let D := c.density.toRat
  let A := c.area.toRat
  let Y := c.minYield.toRat
  if h : ChipYieldCheck D A Y then
    pure ⟨D, A, Y, h⟩
  else
    unless decide (0 ≤ D ∧ 0 ≤ A) do throw "density, area: must not be negative"
    let got := ExpBounds.expHiQ (-(D * A))
    throw s!"yield: at most {showShort (got * 100)}% of the dies are free of defects, less than \
      the {showShort (Y * 100)}% claimed. A smaller die or a cleaner process raises it"

/-- `verifyChipYield` of a certificate's JSON value. -/
def verifyChipYieldOfJson (j : Json) : Except String VerifiedChipYield := do
  let c ← fromJson? (α := ChipYieldLit) j
  verifyChipYield c

/-- Parse a JSON string and `verifyChipYield` it. -/
def verifyChipYieldJson (s : String) : Except String VerifiedChipYield := do
  let j ← Json.parse s
  verifyChipYieldOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyChipYield

open Englib.Run Englib.Cert

/-- Checks `chip-yield` certificates. -/
def checkChipYield : KindCheck := .json fun j => do
  let V ← verifyChipYieldOfJson j
  pure ("yield-ok",
    s!"  (at least {showShort (ExpBounds.expLoQ (-(V.D * V.A)) * 100)}% good; ",
    ["defects independent and uniform (Poisson): clustered defects give higher yields",
      "killer defects only; parametric losses not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "chip-yield", check := checkChipYield }]

end Englib.Cert.Kinds.NanotechnologyChipYield
