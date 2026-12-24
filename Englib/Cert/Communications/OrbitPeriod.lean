/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Trig.Defs
public import Englib.Core.Elementary.Sqrt.Defs

/-!
# Orbit period certificates (JSON)

An `orbit-period` certificate claims that a satellite on a circular orbit of radius `r` goes round
in at most a given time (`Englib.Communications.Orbit`): gravity holds it on the circle exactly when
`r³ = μ T² / (4π²)`. The checker uses a rational upper bound of `π`.

```json
{ "kind": "orbit-period", "mu": {...}, "radius": {...}, "maxPeriod": {...} }
```

Units: SI (m³/s², m, s), or any consistent set.

## Main definitions

* `Cert.OrbitPeriodLit`, `Cert.VerifiedOrbitPeriod`, `Cert.verifyOrbitPeriodJson`.

## Main statements

* `Cert.VerifiedOrbitPeriod.period_le` (in `Englib.Cert.Communications.OrbitPeriod.Meaning`):
  **every circular orbit of this radius has a period at
  most the claim**.

## Tags

certificate, JSON, orbit period, Kepler's third law, satellite
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure OrbitPeriodLit where
  /-- Must be `"orbit-period"`. -/
  kind : String
  /-- Gravitational constant of the planet `μ = G M`. -/
  mu : RatLit
  /-- Radius of the orbit, from the centre. -/
  radius : RatLit
  /-- Largest period claimed. -/
  maxPeriod : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `4 π² r³ / μ ≤ T_max²`, with `π` bounded above. -/
def OrbitPeriodCheck (mu r Tmax : Rat) : Prop :=
  0 < mu ∧ 0 < r ∧ 0 ≤ Tmax ∧ 4 * TrigBounds.piHi ^ 2 * r ^ 3 / mu ≤ Tmax ^ 2

instance (mu r Tmax : Rat) : Decidable (OrbitPeriodCheck mu r Tmax) := by
  unfold OrbitPeriodCheck; infer_instance

/-- A verified `orbit-period` certificate. -/
structure VerifiedOrbitPeriod where
  /-- Gravitational constant of the planet `μ = G M`. -/
  mu : Rat
  /-- Radius of the orbit, from the centre. -/
  r : Rat
  /-- Largest period claimed. -/
  Tmax : Rat
  /-- **Proof** of the check. -/
  ok : OrbitPeriodCheck mu r Tmax

/-- Validate a raw `orbit-period` certificate. -/
def verifyOrbitPeriod (c : OrbitPeriodLit) : Except String VerifiedOrbitPeriod := do
  unless c.kind = "orbit-period" do
    throw s!"kind: expected \"orbit-period\", got \"{c.kind}\""
  checkVector "data" #[c.mu, c.radius, c.maxPeriod] 3
  let mu := c.mu.toRat
  let r := c.radius.toRat
  let Tmax := c.maxPeriod.toRat
  if h : OrbitPeriodCheck mu r Tmax then
    pure ⟨mu, r, Tmax, h⟩
  else
    unless decide (0 < mu ∧ 0 < r) do throw "mu, radius: must be positive"
    unless decide (0 ≤ Tmax) do throw "maxPeriod: must not be negative"
    throw s!"period: about {showShort (SqrtBounds.lo (4 * TrigBounds.piHi ^ 2 * r ^ 3 / mu))}, \
      above the {showShort Tmax} claimed. A lower orbit goes round faster"

/-- `verifyOrbitPeriod` of a certificate's JSON value. -/
def verifyOrbitPeriodOfJson (j : Json) : Except String VerifiedOrbitPeriod := do
  let c ← fromJson? (α := OrbitPeriodLit) j
  verifyOrbitPeriod c

/-- Parse a JSON string and `verifyOrbitPeriod` it. -/
def verifyOrbitPeriodJson (s : String) : Except String VerifiedOrbitPeriod := do
  let j ← Json.parse s
  verifyOrbitPeriodOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsOrbitPeriod

open Englib.Run Englib.Cert

/-- Checks `orbit-period` certificates. -/
def checkOrbitPeriod : KindCheck := .json fun j => do
  let V ← verifyOrbitPeriodOfJson j
  pure ("period-ok",
    s!"  (at most {showShort (SqrtBounds.hi (4 * TrigBounds.piHi ^ 2 * V.r ^ 3 / V.mu))}; ",
    ["a circular orbit around one spherical planet: no drag, no flattening",
      "the radius from the centre of the planet, not the height"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "orbit-period", check := checkOrbitPeriod }]

end Englib.Cert.Kinds.CommunicationsOrbitPeriod
