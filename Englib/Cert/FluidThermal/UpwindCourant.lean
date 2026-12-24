/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Numerics.Upwind.Defs

/-!
# Upwind scheme step certificates (JSON)

An `upwind-courant` certificate claims that a first-order upwind step of the advection equation
makes no new highs or lows (`Englib.FluidThermal.Numerics.Upwind`): with the Courant number `ν = c
Δt / Δx` between 0 and 1, each new value lies between its two old neighbours.

```json
{ "kind": "upwind-courant", "speed": {...}, "timeStep": {...}, "cellSize": {...} }
```

Units: m/s, s, m (or any consistent set).

## Main definitions

* `Cert.UpwindCourantLit`, `Cert.VerifiedUpwindCourant`, `Cert.verifyUpwindCourantJson`.

## Main statements

* `Cert.VerifiedUpwindCourant.bounded` (in `Englib.Cert.FluidThermal.UpwindCourant.Meaning`):
  **every step makes no new highs or lows**.

## Tags

certificate, JSON, CFL condition, upwind scheme, advection
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure UpwindCourantLit where
  /-- Must be `"upwind-courant"`. -/
  kind : String
  /-- Advection speed. -/
  speed : RatLit
  /-- Time step. -/
  timeStep : RatLit
  /-- Cell size. -/
  cellSize : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive cell and `0 ≤ c Δt / Δx ≤ 1`. -/
def UpwindCourantCheck (c dt dx : Rat) : Prop :=
  0 < dx ∧ 0 ≤ c * dt / dx ∧ c * dt / dx ≤ 1

instance (c dt dx : Rat) : Decidable (UpwindCourantCheck c dt dx) := by
  unfold UpwindCourantCheck; infer_instance

/-- A verified `upwind-courant` certificate. -/
structure VerifiedUpwindCourant where
  /-- Advection speed. -/
  c : Rat
  /-- Time step. -/
  dt : Rat
  /-- Cell size. -/
  dx : Rat
  /-- **Proof** of the check. -/
  ok : UpwindCourantCheck c dt dx

/-- Validate a raw `upwind-courant` certificate. -/
def verifyUpwindCourant (cert : UpwindCourantLit) : Except String VerifiedUpwindCourant := do
  unless cert.kind = "upwind-courant" do
    throw s!"kind: expected \"upwind-courant\", got \"{cert.kind}\""
  checkVector "data" #[cert.speed, cert.timeStep, cert.cellSize] 3
  let c := cert.speed.toRat
  let dt := cert.timeStep.toRat
  let dx := cert.cellSize.toRat
  if hok : UpwindCourantCheck c dt dx then
    pure ⟨c, dt, dx, hok⟩
  else
    unless decide (0 < dx) do throw "cellSize: must be positive"
    let ν := c * dt / dx
    unless decide (0 ≤ ν) do throw s!"Courant: {showShort ν}, negative: upwind from the other side"
    throw s!"Courant: {showShort ν}, above 1. A step of at most {showShort (dx / c)} keeps it at 1"

/-- `verifyUpwindCourant` of a certificate's JSON value. -/
def verifyUpwindCourantOfJson (j : Json) : Except String VerifiedUpwindCourant := do
  let cert ← fromJson? (α := UpwindCourantLit) j
  verifyUpwindCourant cert

/-- Parse a JSON string and `verifyUpwindCourant` it. -/
def verifyUpwindCourantJson (s : String) : Except String VerifiedUpwindCourant := do
  let j ← Json.parse s
  verifyUpwindCourantOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalUpwindCourant

open Englib.Run Englib.Cert

/-- Checks `upwind-courant` certificates. -/
def checkUpwindCourant : KindCheck := .json fun j => do
  let V ← verifyUpwindCourantOfJson j
  pure ("stable",
    s!"  (Courant {showShort (V.c * V.dt / V.dx)}; ",
    ["one-dimensional linear advection with a constant speed on a uniform grid",
      "first-order upwind smears fronts: accuracy is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "upwind-courant", check := checkUpwindCourant }]

end Englib.Cert.Kinds.FluidThermalUpwindCourant
