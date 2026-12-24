/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Sqrt.Defs

/-!
# Hall–Petch yield strength certificates (JSON)

A `hall-petch` certificate claims that a metal with a grain size yields at least at a stress, and so
does any finer-grained one (`Englib.Materials.GrainSize`, Hall–Petch): `σ = σ₀ + k / √d`, with the
square root bounded exactly.

```json
{ "kind": "hall-petch", "friction": {...}, "coefficient": {...}, "grain": {...}, "minYield": {...}
  }
```

Units: MPa, MPa·√m, m (or MPa·√mm with mm).

## Main definitions

* `Cert.HallPetchLit`, `Cert.VerifiedHallPetch`, `Cert.verifyHallPetchJson`.

## Main statements

* `Cert.VerifiedHallPetch.yield_ge` (in `Englib.Cert.Materials.HallPetch.Meaning`): **the metal
  yields at least at the stress claimed**, and so
  does any finer grain.

## Tags

certificate, JSON, Hall-Petch, grain size, yield strength
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HallPetchLit where
  /-- Must be `"hall-petch"`. -/
  kind : String
  /-- Friction stress σ₀ (MPa). -/
  friction : RatLit
  /-- Hall–Petch coefficient. -/
  coefficient : RatLit
  /-- Grain size. -/
  grain : RatLit
  /-- Smallest yield stress claimed (MPa). -/
  minYield : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive grain size, the square root boxed and the stress at least the claim. -/
def HallPetchCheck (s0 k d smin : Rat) : Prop :=
  0 ≤ k ∧ 0 < d ∧ SqrtBounds.Box d (SqrtBounds.lo d) (SqrtBounds.hi d) ∧
    smin ≤ s0 + k / SqrtBounds.hi d

instance (s0 k d smin : Rat) : Decidable (HallPetchCheck s0 k d smin) := by
  unfold HallPetchCheck; infer_instance

/-- A verified `hall-petch` certificate. -/
structure VerifiedHallPetch where
  /-- Friction stress σ₀ (MPa). -/
  s0 : Rat
  /-- Hall–Petch coefficient. -/
  k : Rat
  /-- Grain size. -/
  d : Rat
  /-- Smallest yield stress claimed (MPa). -/
  smin : Rat
  /-- **Proof** of the check. -/
  ok : HallPetchCheck s0 k d smin

/-- Validate a raw `hall-petch` certificate. -/
def verifyHallPetch (cert : HallPetchLit) : Except String VerifiedHallPetch := do
  unless cert.kind = "hall-petch" do
    throw s!"kind: expected \"hall-petch\", got \"{cert.kind}\""
  checkVector "data" #[cert.friction, cert.coefficient, cert.grain, cert.minYield] 4
  let s0 := cert.friction.toRat
  let k := cert.coefficient.toRat
  let d := cert.grain.toRat
  let smin := cert.minYield.toRat
  if hok : HallPetchCheck s0 k d smin then
    pure ⟨s0, k, d, smin, hok⟩
  else
    unless decide (0 ≤ k) do throw "coefficient: must not be negative"
    unless decide (0 < d) do throw "grain: must be positive"
    throw s!"yield: about {showShort (s0 + k / SqrtBounds.hi d)} MPa, less than the \
      {showShort smin} MPa claimed. Finer grains raise it"

/-- `verifyHallPetch` of a certificate's JSON value. -/
def verifyHallPetchOfJson (j : Json) : Except String VerifiedHallPetch := do
  let cert ← fromJson? (α := HallPetchLit) j
  verifyHallPetch cert

/-- Parse a JSON string and `verifyHallPetch` it. -/
def verifyHallPetchJson (s : String) : Except String VerifiedHallPetch := do
  let j ← Json.parse s
  verifyHallPetchOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsHallPetch

open Englib.Run Englib.Cert

/-- Checks `hall-petch` certificates. -/
def checkHallPetch : KindCheck := .json fun j => do
  let V ← verifyHallPetchOfJson j
  pure ("yield-ok",
    s!"  (σ ≥ {showShort (V.s0 + V.k / SqrtBounds.hi V.d)} MPa; ",
    ["σ₀ and k fitted for this alloy and temper; the law fails for nanometre grains",
      "the mean grain size measured by the method the constants were fitted with"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hall-petch", check := checkHallPetch }]

end Englib.Cert.Kinds.MaterialsHallPetch
