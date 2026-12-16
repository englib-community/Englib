/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Numerics.Upwind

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

* `Cert.VerifiedUpwindCourant.bounded`: **every step makes no new highs or lows**.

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
def UpwindCourantCheck (c dt dx : ℚ) : Prop :=
  0 < dx ∧ 0 ≤ c * dt / dx ∧ c * dt / dx ≤ 1

instance (c dt dx : ℚ) : Decidable (UpwindCourantCheck c dt dx) := by
  unfold UpwindCourantCheck; infer_instance

/-- A verified `upwind-courant` certificate. -/
structure VerifiedUpwindCourant where
  /-- Advection speed. -/
  c : ℚ
  /-- Time step. -/
  dt : ℚ
  /-- Cell size. -/
  dx : ℚ
  /-- **Proof** of the check. -/
  ok : UpwindCourantCheck c dt dx

/-- **Every step makes no new highs or lows**, whatever the values. -/
theorem VerifiedUpwindCourant.bounded (V : VerifiedUpwindCourant) (uL u : ℚ) :
    min uL u ≤ Upwind.step (V.c * V.dt / V.dx) uL u ∧
      Upwind.step (V.c * V.dt / V.dx) uL u ≤ max uL u :=
  Upwind.step_mem V.ok.2.1 V.ok.2.2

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

/-- Parse a JSON string and `verifyUpwindCourant` it. -/
def verifyUpwindCourantJson (s : String) : Except String VerifiedUpwindCourant := do
  let j ← Json.parse s
  let cert ← fromJson? (α := UpwindCourantLit) j
  verifyUpwindCourant cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalUpwindCourant

open Englib.Run Englib.Cert

/-- Checks `upwind-courant` certificates. -/
def checkUpwindCourant : KindCheck := .simple fun contents => do
  let V ← verifyUpwindCourantJson contents
  pure ("stable",
    s!"  (Courant {showShort (V.c * V.dt / V.dx)}; ",
    ["one-dimensional linear advection with a constant speed on a uniform grid",
      "first-order upwind smears fronts: accuracy is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "upwind-courant", check := checkUpwindCourant }]

end Englib.Cert.Kinds.FluidThermalUpwindCourant
