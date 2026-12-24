/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Rocket Δv certificates (JSON)

A `rocket-delta-v` certificate claims that a rocket stage with exhaust speed `u`, burning from the
mass `m₀` down to `m_f`, gains at least a speed `Δv` (`Englib.Aerospace.Flight`, rocket equation):
the gain is `u ln(m₀ / m_f)`. The checker bounds the exponential of `Δv / u` exactly.

```json
{ "kind": "rocket-delta-v", "exhaustSpeed": {...}, "initialMass": {...}, "finalMass": {...},
  "deltaV": {...} }
```

Units: one speed unit for `u` and `Δv`; one mass unit for both masses.

## Main definitions

* `Cert.RocketDeltaVLit`, `Cert.VerifiedRocketDeltaV`, `Cert.verifyRocketDeltaVJson`.

## Main statements

* `Cert.VerifiedRocketDeltaV.dv_le` (in `Englib.Cert.Aerospace.RocketDeltaV.Meaning`): **the speed
  gain is at least the claim**.
* `Cert.VerifiedRocketDeltaV.gain` (in `Englib.Cert.Aerospace.RocketDeltaV.Meaning`): every rocket
  obeying the rocket equation gains it.

## Tags

certificate, JSON, rocket equation, delta-v, Tsiolkovsky
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RocketDeltaVLit where
  /-- Must be `"rocket-delta-v"`. -/
  kind : String
  /-- Effective exhaust speed. -/
  exhaustSpeed : RatLit
  /-- Mass at ignition. -/
  initialMass : RatLit
  /-- Mass at burnout. -/
  finalMass : RatLit
  /-- Smallest speed gain claimed. -/
  deltaV : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `e^(Δv / u) ≤ m₀ / m_f`, through an upper bound of the
exponential. -/
def RocketDeltaVCheck (u m0 mf dv : Rat) : Prop :=
  0 < u ∧ 0 < mf ∧ mf ≤ m0 ∧ ExpBounds.expHiQ (dv / u) ≤ m0 / mf

instance (u m0 mf dv : Rat) : Decidable (RocketDeltaVCheck u m0 mf dv) := by
  unfold RocketDeltaVCheck; infer_instance

/-- A verified `rocket-delta-v` certificate. -/
structure VerifiedRocketDeltaV where
  /-- Effective exhaust speed. -/
  u : Rat
  /-- Mass at ignition. -/
  m0 : Rat
  /-- Mass at burnout. -/
  mf : Rat
  /-- Smallest speed gain claimed. -/
  dv : Rat
  /-- **Proof** of the check. -/
  ok : RocketDeltaVCheck u m0 mf dv

/-- Validate a raw `rocket-delta-v` certificate. -/
def verifyRocketDeltaV (c : RocketDeltaVLit) : Except String VerifiedRocketDeltaV := do
  unless c.kind = "rocket-delta-v" do
    throw s!"kind: expected \"rocket-delta-v\", got \"{c.kind}\""
  checkVector "data" #[c.exhaustSpeed, c.initialMass, c.finalMass, c.deltaV] 4
  let u := c.exhaustSpeed.toRat
  let m0 := c.initialMass.toRat
  let mf := c.finalMass.toRat
  let dv := c.deltaV.toRat
  if h : RocketDeltaVCheck u m0 mf dv then
    pure ⟨u, m0, mf, dv, h⟩
  else
    unless decide (0 < u) do throw "exhaustSpeed: must be positive"
    unless decide (0 < mf) do throw "finalMass: must be positive"
    unless decide (mf ≤ m0) do throw "initialMass: must be at least the final mass"
    throw s!"delta-v: the mass ratio {showShort (m0 / mf)} is below the \
      {showShort (ExpBounds.expHiQ (dv / u))} needed for {showShort dv}. More propellant or a \
      higher exhaust speed helps"

/-- `verifyRocketDeltaV` of a certificate's JSON value. -/
def verifyRocketDeltaVOfJson (j : Json) : Except String VerifiedRocketDeltaV := do
  let c ← fromJson? (α := RocketDeltaVLit) j
  verifyRocketDeltaV c

/-- Parse a JSON string and `verifyRocketDeltaV` it. -/
def verifyRocketDeltaVJson (s : String) : Except String VerifiedRocketDeltaV := do
  let j ← Json.parse s
  verifyRocketDeltaVOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceRocketDeltaV

open Englib.Run Englib.Cert

/-- Checks `rocket-delta-v` certificates. -/
def checkRocketDeltaV : KindCheck := .json fun j => do
  let V ← verifyRocketDeltaVOfJson j
  pure ("delta-v-ok",
    s!"  (mass ratio {showShort (V.m0 / V.mf)}; ",
    ["no gravity or drag losses: subtract them from the gain",
      "one constant effective exhaust speed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "rocket-delta-v", check := checkRocketDeltaV }]

end Englib.Cert.Kinds.AerospaceRocketDeltaV
