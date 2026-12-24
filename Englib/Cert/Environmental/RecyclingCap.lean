/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

/-!
# Recycling cap certificates (JSON)

A `recycling-cap` certificate claims an upper bound on how much use a mass of new material gives
when a share `r` is recovered and used again each round (`Englib.Environmental.LifeCycle`): after
any number of rounds, the total used is at most `m / (1 − r)`. It refuses claims of more material
than recycling can give.

```json
{ "kind": "recycling-cap", "virgin": {...}, "recovered": {...}, "maxTotal": {...} }
```

Units: one mass unit; the recovered share is a fraction.

## Main definitions

* `Cert.RecyclingCapLit`, `Cert.VerifiedRecyclingCap`, `Cert.verifyRecyclingCapJson`.

## Main statements

* `Cert.VerifiedRecyclingCap.total_le` (in `Englib.Cert.Environmental.RecyclingCap.Meaning`):
  **after any number of rounds the total use is at most
  the bound**.

## Tags

certificate, JSON, recycling, circular economy, material use
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RecyclingCapLit where
  /-- Must be `"recycling-cap"`. -/
  kind : String
  /-- Mass of new material. -/
  virgin : RatLit
  /-- Share recovered each round. -/
  recovered : RatLit
  /-- Total use claimed as the bound. -/
  maxTotal : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ r < 1`, `0 ≤ m` and `m / (1 − r) ≤ M`. -/
def RecyclingCapCheck (m r M : Rat) : Prop :=
  0 ≤ m ∧ 0 ≤ r ∧ r < 1 ∧ m / (1 - r) ≤ M

instance (m r M : Rat) : Decidable (RecyclingCapCheck m r M) := by
  unfold RecyclingCapCheck; infer_instance

/-- A verified `recycling-cap` certificate. -/
structure VerifiedRecyclingCap where
  /-- Mass of new material. -/
  m : Rat
  /-- Share recovered each round. -/
  r : Rat
  /-- Total use claimed as the bound. -/
  M : Rat
  /-- **Proof** of the check. -/
  ok : RecyclingCapCheck m r M

/-- Validate a raw `recycling-cap` certificate. -/
def verifyRecyclingCap (c : RecyclingCapLit) : Except String VerifiedRecyclingCap := do
  unless c.kind = "recycling-cap" do
    throw s!"kind: expected \"recycling-cap\", got \"{c.kind}\""
  checkVector "data" #[c.virgin, c.recovered, c.maxTotal] 3
  let m := c.virgin.toRat
  let r := c.recovered.toRat
  let M := c.maxTotal.toRat
  if h : RecyclingCapCheck m r M then
    pure ⟨m, r, M, h⟩
  else
    unless decide (0 ≤ m ∧ 0 ≤ r) do throw "virgin, recovered: must not be negative"
    unless decide (r < 1) do throw "recovered: must be below 1"
    throw s!"recycling: up to {showShort (m / (1 - r))} can be used in total, more than the bound \
      of {showShort M} claimed"

/-- `verifyRecyclingCap` of a certificate's JSON value. -/
def verifyRecyclingCapOfJson (j : Json) : Except String VerifiedRecyclingCap := do
  let c ← fromJson? (α := RecyclingCapLit) j
  verifyRecyclingCap c

/-- Parse a JSON string and `verifyRecyclingCap` it. -/
def verifyRecyclingCapJson (s : String) : Except String VerifiedRecyclingCap := do
  let j ← Json.parse s
  verifyRecyclingCapOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalRecyclingCap

open Englib.Run Englib.Cert

/-- Checks `recycling-cap` certificates. -/
def checkRecyclingCap : KindCheck := .json fun j => do
  let V ← verifyRecyclingCapOfJson j
  pure ("bound-ok",
    s!"  (at most {showShort (V.m / (1 - V.r))} in total; ",
    ["the same share recovered every round",
      "quality loss across rounds not modelled"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "recycling-cap", check := checkRecyclingCap }]

end Englib.Cert.Kinds.EnvironmentalRecyclingCap
