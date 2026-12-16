/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.LifeCycle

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

* `Cert.VerifiedRecyclingCap.total_le`: **after any number of rounds the total use is at most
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
def RecyclingCapCheck (m r M : ℚ) : Prop :=
  0 ≤ m ∧ 0 ≤ r ∧ r < 1 ∧ m / (1 - r) ≤ M

instance (m r M : ℚ) : Decidable (RecyclingCapCheck m r M) := by
  unfold RecyclingCapCheck; infer_instance

/-- A verified `recycling-cap` certificate. -/
structure VerifiedRecyclingCap where
  /-- Mass of new material. -/
  m : ℚ
  /-- Share recovered each round. -/
  r : ℚ
  /-- Total use claimed as the bound. -/
  M : ℚ
  /-- **Proof** of the check. -/
  ok : RecyclingCapCheck m r M

/-- **After any number of rounds the total use is at most the bound.** -/
theorem VerifiedRecyclingCap.total_le (V : VerifiedRecyclingCap) (n : ℕ) :
    V.m * ∑ k ∈ Finset.range n, V.r ^ k ≤ V.M := by
  obtain ⟨hm, h0, h1, h⟩ := V.ok
  refine le_trans ?_ h
  have := mul_le_mul_of_nonneg_left (LifeCycle.recycle h0 h1 n) hm
  rwa [mul_one_div] at this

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

/-- Parse a JSON string and `verifyRecyclingCap` it. -/
def verifyRecyclingCapJson (s : String) : Except String VerifiedRecyclingCap := do
  let j ← Json.parse s
  let c ← fromJson? (α := RecyclingCapLit) j
  verifyRecyclingCap c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalRecyclingCap

open Englib.Run Englib.Cert

/-- Checks `recycling-cap` certificates. -/
def checkRecyclingCap : KindCheck := .simple fun contents => do
  let V ← verifyRecyclingCapJson contents
  pure ("bound-ok",
    s!"  (at most {showShort (V.m / (1 - V.r))} in total; ",
    ["the same share recovered every round",
      "quality loss across rounds not modelled"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "recycling-cap", check := checkRecyclingCap }]

end Englib.Cert.Kinds.EnvironmentalRecyclingCap
