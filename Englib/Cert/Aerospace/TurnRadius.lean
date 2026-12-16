/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Sqrt
public import Englib.Aerospace.TurnRadius

/-!
# Level turn radius certificates (JSON)

A `turn-radius` certificate claims that an aircraft turning level at a speed with a load factor
turns within a radius, and so with any higher load factor (`Englib.Aerospace.TurnRadius`): the
radius is `v² / (g √(n² − 1))`, with the square root bounded exactly.

```json
{ "kind": "turn-radius", "speed": {...}, "gravity": {...}, "loadFactor": {...}, "maxRadius": {...}
  }
```

Units: m/s, m/s², m; the load factor has none.

## Main definitions

* `Cert.TurnRadiusLit`, `Cert.VerifiedTurnRadius`, `Cert.verifyTurnRadiusJson`.

## Main statements

* `Cert.VerifiedTurnRadius.within`: **the aircraft turns within the radius claimed**.

## Tags

certificate, JSON, level turn, load factor, turn radius
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TurnRadiusLit where
  /-- Must be `"turn-radius"`. -/
  kind : String
  /-- True airspeed (m/s). -/
  speed : RatLit
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Load factor (lift over weight). -/
  loadFactor : RatLit
  /-- Largest radius claimed (m). -/
  maxRadius : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive gravity, `n > 1`, the square root boxed and the radius at most the claim. -/
def TurnRadiusCheck (v g n Rm : ℚ) : Prop :=
  0 < g ∧ 1 < n ∧ SqrtBounds.Box (n ^ 2 - 1) (SqrtBounds.lo (n ^ 2 - 1))
      (SqrtBounds.hi (n ^ 2 - 1)) ∧ 0 < SqrtBounds.lo (n ^ 2 - 1) ∧
    v ^ 2 / (g * SqrtBounds.lo (n ^ 2 - 1)) ≤ Rm

instance (v g n Rm : ℚ) : Decidable (TurnRadiusCheck v g n Rm) := by
  unfold TurnRadiusCheck; infer_instance

/-- A verified `turn-radius` certificate. -/
structure VerifiedTurnRadius where
  /-- True airspeed (m/s). -/
  v : ℚ
  /-- Acceleration of gravity (m/s²). -/
  g : ℚ
  /-- Load factor (lift over weight). -/
  n : ℚ
  /-- Largest radius claimed (m). -/
  Rm : ℚ
  /-- **Proof** of the check. -/
  ok : TurnRadiusCheck v g n Rm

/-- **The aircraft turns within the radius claimed**, at this load factor and any higher one. -/
theorem VerifiedTurnRadius.within (V : VerifiedTurnRadius) {n' : ℝ} (h : (V.n : ℝ) ≤ n') :
    TurnRadius.radius V.v V.g n' ≤ V.Rm := by
  obtain ⟨hg, hn, b, hl, hle⟩ := V.ok
  have l := SqrtBounds.lo_le b
  push_cast at l
  have hg' : (0 : ℝ) < V.g := by exact_mod_cast hg
  have hn' : (1 : ℝ) < V.n := by exact_mod_cast hn
  have hl' : (0 : ℝ) < (SqrtBounds.lo (V.n ^ 2 - 1) : ℝ) := by exact_mod_cast hl
  have h2 : (((V.v ^ 2 / (V.g * SqrtBounds.lo (V.n ^ 2 - 1))) : ℚ) : ℝ) ≤ (V.Rm : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have key : TurnRadius.radius V.v V.g V.n ≤
      (V.v : ℝ) ^ 2 / (V.g * (SqrtBounds.lo (V.n ^ 2 - 1) : ℝ)) := by
    unfold TurnRadius.radius
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hg' hl')
      (mul_le_mul_of_nonneg_left l hg'.le)
  exact (TurnRadius.radius_anti hg' hn' h).trans (key.trans h2)

/-- Validate a raw `turn-radius` certificate. -/
def verifyTurnRadius (cert : TurnRadiusLit) : Except String VerifiedTurnRadius := do
  unless cert.kind = "turn-radius" do
    throw s!"kind: expected \"turn-radius\", got \"{cert.kind}\""
  checkVector "data" #[cert.speed, cert.gravity, cert.loadFactor, cert.maxRadius] 4
  let v := cert.speed.toRat
  let g := cert.gravity.toRat
  let n := cert.loadFactor.toRat
  let Rm := cert.maxRadius.toRat
  if hok : TurnRadiusCheck v g n Rm then
    pure ⟨v, g, n, Rm, hok⟩
  else
    unless decide (0 < g) do throw "gravity: must be positive"
    unless decide (1 < n) do throw "loadFactor: must be above 1 to turn"
    throw s!"radius: about {showShort (v ^ 2 / (g * SqrtBounds.lo (n ^ 2 - 1)))} m, more than the \
      {showShort Rm} m claimed. A higher load factor tightens it"

/-- Parse a JSON string and `verifyTurnRadius` it. -/
def verifyTurnRadiusJson (s : String) : Except String VerifiedTurnRadius := do
  let j ← Json.parse s
  let cert ← fromJson? (α := TurnRadiusLit) j
  verifyTurnRadius cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceTurnRadius

open Englib.Run Englib.Cert

/-- Checks `turn-radius` certificates. -/
def checkTurnRadius : KindCheck := .simple fun contents => do
  let V ← verifyTurnRadiusJson contents
  pure ("within",
    s!"  (radius ≤ {showShort (V.v ^ 2 / (V.g * SqrtBounds.lo (V.n ^ 2 - 1)))} m; ",
    ["a steady, level, coordinated turn",
      "the load factor within the aircraft's limits and above its stall boundary: other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "turn-radius", check := checkTurnRadius }]

end Englib.Cert.Kinds.AerospaceTurnRadius
