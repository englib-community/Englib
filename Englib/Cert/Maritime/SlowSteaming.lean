/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.SlowSteaming

/-!
# Voyage fuel certificates (JSON)

A `voyage-fuel` certificate claims that a ship has enough fuel on board for a voyage at a
given speed, by the cube law (`Englib.Maritime.SlowSteaming`): it burns `k V³` per hour, so the
voyage of length `d` uses `k V² d`:

```json
{ "kind": "voyage-fuel", "coefficient": {...}, "speed": {...}, "distance": {...},
  "fuel": {...} }
```

Units: t per hour per knot³, kn, nmi, t.

## Main definitions

* `Cert.VoyageLit`, `Cert.VerifiedVoyage`, `Cert.verifyVoyageJson`.

## Main statements

* `Cert.VerifiedVoyage.trip_le`: **the voyage uses at most the fuel on board**, at the speed
  given and any lower one.

## Tags

certificate, JSON, fuel, voyage, slow steaming, cube law
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure VoyageLit where
  /-- Must be `"voyage-fuel"`. -/
  kind : String
  /-- Coefficient `k` of the cube law (t/h/kn³). -/
  coefficient : RatLit
  /-- Speed (kn). -/
  speed : RatLit
  /-- Length of the voyage (nmi). -/
  distance : RatLit
  /-- Fuel on board, less the reserve (t). -/
  fuel : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the fuel of the voyage at most the fuel on board. -/
def VoyageCheck (k V d F : ℚ) : Prop := 0 ≤ k ∧ 0 < V ∧ 0 ≤ d ∧ SlowSteaming.trip k V d ≤ F

instance (k V d F : ℚ) : Decidable (VoyageCheck k V d F) := by
  unfold VoyageCheck; infer_instance

/-- A verified `voyage-fuel` certificate. -/
structure VerifiedVoyage where
  /-- Coefficient. -/
  k : ℚ
  /-- Speed (kn). -/
  V : ℚ
  /-- Distance (nmi). -/
  d : ℚ
  /-- Fuel on board (t). -/
  F : ℚ
  /-- **Proof** of the check. -/
  ok : VoyageCheck k V d F

/-- **The voyage uses at most the fuel on board**, at every speed `0 < W ≤ V`. -/
theorem VerifiedVoyage.trip_le (C : VerifiedVoyage) {W : ℚ} (h0 : 0 < W) (hW : W ≤ C.V) :
    SlowSteaming.trip C.k W C.d ≤ C.F :=
  (SlowSteaming.trip_mono C.ok.1 C.ok.2.2.1 h0 hW).trans C.ok.2.2.2

/-- Validate a raw `voyage-fuel` certificate. -/
def verifyVoyage (c : VoyageLit) : Except String VerifiedVoyage := do
  unless c.kind = "voyage-fuel" do throw s!"kind: expected \"voyage-fuel\", got \"{c.kind}\""
  checkVector "data" #[c.coefficient, c.speed, c.distance, c.fuel] 4
  let k := c.coefficient.toRat
  let V := c.speed.toRat
  let d := c.distance.toRat
  let F := c.fuel.toRat
  if h : VoyageCheck k V d F then
    pure ⟨k, V, d, F, h⟩
  else
    unless decide (0 ≤ k ∧ 0 ≤ d) do throw "coefficient, distance: must not be negative"
    unless decide (0 < V) do throw "speed: must be positive"
    let need := SlowSteaming.trip k V d
    -- the speed at which the fuel is just enough: `k W² d = F`
    throw s!"fuel: the voyage at {showShort V} kn uses {showShort need} t, more than the \
      {showShort F} t on board{beyondText need F}. The fuel grows as the square of the speed: \
      {showShort (V * 9 / 10)} kn would use {showShort (SlowSteaming.trip k (V * 9 / 10) d)} t"

/-- Parse a JSON string and `verifyVoyage` it. -/
def verifyVoyageJson (s : String) : Except String VerifiedVoyage := do
  let j ← Json.parse s
  let c ← fromJson? (α := VoyageLit) j
  verifyVoyage c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeSlowSteaming

open Englib.Run Englib.Cert

/-- Checks `voyage-fuel` certificates. -/
def checkVoyage : KindCheck := .simple fun contents => do
  let C ← verifyVoyageJson contents
  pure ("fuel-ok",
    s!"  ({showShort (SlowSteaming.trip C.k C.V C.d)} t at {showShort C.V} kn, " ++
      s!"{showShort C.F} t on board; ",
    ["the cube law near the design speed, with k fitted to the ship",
      "draught, fouling, weather and currents change k; keep a reserve"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "voyage-fuel", check := checkVoyage }]

end Englib.Cert.Kinds.MaritimeSlowSteaming
