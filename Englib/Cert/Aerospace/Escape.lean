/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.Flight
public import Englib.Core.Elementary.Sqrt

/-!
# Escape speed certificates (JSON)

An `escape-speed` certificate claims that a body moving at the speed `v` at the distance `r` from
the centre of a planet escapes it (`Englib.Aerospace.Flight`): its energy `v²/2 − μ/r` is not
negative exactly when `v² ≥ 2μ/r`, and the same speed escapes from any greater distance.

```json
{ "kind": "escape-speed", "mu": {...}, "radius": {...}, "speed": {...} }
```

Units: SI (m³/s² for `μ`, m, m/s), or any consistent set.

## Main definitions

* `Cert.EscapeLit`, `Cert.VerifiedEscape`, `Cert.verifyEscapeJson`.

## Main statements

* `Cert.VerifiedEscape.escapes`: **the body escapes**, from this distance and any greater one.

## Tags

certificate, JSON, escape speed, orbital energy
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EscapeLit where
  /-- Must be `"escape-speed"`. -/
  kind : String
  /-- Gravitational constant of the planet `μ = G M`. -/
  mu : RatLit
  /-- Distance from the centre. -/
  radius : RatLit
  /-- Speed. -/
  speed : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `2μ/r ≤ v²`. -/
def EscapeCheck (mu r v : ℚ) : Prop :=
  0 ≤ mu ∧ 0 < r ∧ 2 * mu / r ≤ v ^ 2

instance (mu r v : ℚ) : Decidable (EscapeCheck mu r v) := by
  unfold EscapeCheck; infer_instance

/-- A verified `escape-speed` certificate. -/
structure VerifiedEscape where
  /-- Gravitational constant of the planet `μ = G M`. -/
  mu : ℚ
  /-- Distance from the centre. -/
  r : ℚ
  /-- Speed. -/
  v : ℚ
  /-- **Proof** of the check. -/
  ok : EscapeCheck mu r v

/-- **The body escapes**: its energy is not negative at this distance and any greater one. -/
theorem VerifiedEscape.escapes (V : VerifiedEscape) {s : ℝ} (hs : (V.r : ℝ) ≤ s) :
    0 ≤ (V.v : ℝ) ^ 2 / 2 - V.mu / s := by
  obtain ⟨hm, hr, h⟩ := V.ok
  have hm' : (0 : ℝ) ≤ V.mu := by exact_mod_cast hm
  have hr' : (0 : ℝ) < V.r := by exact_mod_cast hr
  have h' : 2 * (V.mu : ℝ) / V.r ≤ V.v ^ 2 := by exact_mod_cast h
  refine Flight.escape.2 (le_trans ?_ h')
  exact div_le_div_of_nonneg_left (by positivity) hr' hs

/-- Validate a raw `escape-speed` certificate. -/
def verifyEscape (c : EscapeLit) : Except String VerifiedEscape := do
  unless c.kind = "escape-speed" do
    throw s!"kind: expected \"escape-speed\", got \"{c.kind}\""
  checkVector "data" #[c.mu, c.radius, c.speed] 3
  let mu := c.mu.toRat
  let r := c.radius.toRat
  let v := c.speed.toRat
  if h : EscapeCheck mu r v then
    pure ⟨mu, r, v, h⟩
  else
    unless decide (0 ≤ mu) do throw "mu: must not be negative"
    unless decide (0 < r) do throw "radius: must be positive"
    throw s!"escape: v² = {showShort (v ^ 2)}, below 2μ/r = {showShort (2 * mu / r)}. The escape \
      speed there is about {showShort (SqrtBounds.hi (2 * mu / r))}"

/-- Parse a JSON string and `verifyEscape` it. -/
def verifyEscapeJson (s : String) : Except String VerifiedEscape := do
  let j ← Json.parse s
  let c ← fromJson? (α := EscapeLit) j
  verifyEscape c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceEscape

open Englib.Run Englib.Cert

/-- Checks `escape-speed` certificates. -/
def checkEscape : KindCheck := .simple fun contents => do
  let V ← verifyEscapeJson contents
  pure ("escapes",
    s!"  (escape speed about {showShort (SqrtBounds.hi (2 * V.mu / V.r))}; ",
    ["one spherical planet, nothing else: no drag, no other bodies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "escape-speed", check := checkEscape }]

end Englib.Cert.Kinds.AerospaceEscape
