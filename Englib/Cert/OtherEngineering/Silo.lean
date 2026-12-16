/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Silo
public import Englib.Core.Elementary.Exp

/-!
# Silo pressure certificates (JSON)

A `silo-pressure` certificate claims that the pressure of a stored material (grain, powder) in a
silo stays at most a given value down to a depth, and so above it
(`Englib.OtherEngineering.Silo`, Janssen): the walls carry part of the weight, and the pressure
at the depth `z` is `(w / k) (1 − e^(−k z))`, never above `w / k`.

```json
{ "kind": "silo-pressure", "weight": {...}, "friction": {...}, "depth": {...}, "maxPressure":
  {...} }
```

Units: N/m³ for `w`, 1/m for `k`, m, Pa.

## Main definitions

* `Cert.SiloLit`, `Cert.VerifiedSilo`, `Cert.verifySiloJson`.

## Main statements

* `Cert.VerifiedSilo.pressure_le`: **the pressure is at most the claim** at every depth down
  to the one given.

## Tags

certificate, JSON, silo, Janssen, bulk solids
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SiloLit where
  /-- Must be `"silo-pressure"`. -/
  kind : String
  /-- Weight per volume of the material (N/m³). -/
  weight : RatLit
  /-- Wall friction coefficient of the model (1/m). -/
  friction : RatLit
  /-- Depth below the surface (m). -/
  depth : RatLit
  /-- Largest pressure claimed (Pa). -/
  maxPressure : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and a rational upper bound of the pressure at most the claim. -/
def SiloCheck (w k z P : ℚ) : Prop :=
  0 ≤ w ∧ 0 < k ∧ 0 ≤ z ∧ w / k * (1 - ExpBounds.expLo (-(k * z))) ≤ P

instance (w k z P : ℚ) : Decidable (SiloCheck w k z P) := by
  unfold SiloCheck; infer_instance

/-- A verified `silo-pressure` certificate. -/
structure VerifiedSilo where
  /-- Weight per volume of the material (N/m³). -/
  w : ℚ
  /-- Wall friction coefficient of the model (1/m). -/
  k : ℚ
  /-- Depth below the surface (m). -/
  z : ℚ
  /-- Largest pressure claimed (Pa). -/
  P : ℚ
  /-- **Proof** of the check. -/
  ok : SiloCheck w k z P

/-- **The pressure is at most the claim**, at every depth from the top down to `z`, for every
pressure that obeys the balance of the model. -/
theorem VerifiedSilo.pressure_le (V : VerifiedSilo) {p : ℝ → ℝ} (hp : Silo.IsFilled V.w V.k p)
    {y : ℝ} (hy : y ≤ V.z) : p y ≤ V.P := by
  obtain ⟨hw, hk, -, h⟩ := V.ok
  have hw' : (0 : ℝ) ≤ V.w := by exact_mod_cast hw
  have hk' : (0 : ℝ) < V.k := by exact_mod_cast hk
  have e := ExpBounds.expLo_le (-(V.k * V.z))
  have h' : (V.w : ℝ) / V.k * (1 - ExpBounds.expLo (-(V.k * V.z))) ≤ V.P := by exact_mod_cast h
  rw [hp.eq hk'.ne']
  refine le_trans ?_ h'
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hw' hk'.le)
  have : Real.exp (-(V.k * V.z)) ≤ Real.exp (-(V.k * y)) :=
    Real.exp_le_exp.2 (by nlinarith)
  push_cast at e
  linarith

/-- Validate a raw `silo-pressure` certificate. -/
def verifySilo (c : SiloLit) : Except String VerifiedSilo := do
  unless c.kind = "silo-pressure" do
    throw s!"kind: expected \"silo-pressure\", got \"{c.kind}\""
  checkVector "data" #[c.weight, c.friction, c.depth, c.maxPressure] 4
  let w := c.weight.toRat
  let k := c.friction.toRat
  let z := c.depth.toRat
  let P := c.maxPressure.toRat
  if h : SiloCheck w k z P then
    pure ⟨w, k, z, P, h⟩
  else
    unless decide (0 ≤ w ∧ 0 ≤ z) do throw "weight, depth: must not be negative"
    unless decide (0 < k) do throw "friction: must be positive"
    let got := w / k * (1 - ExpBounds.expHi (-(k * z)))
    throw s!"pressure: at least {showShort (got / 1000)} kPa at {showShort z} m, above the \
      {showShort (P / 1000)} kPa claimed (it never exceeds {showShort (w / k / 1000)} kPa, however \
      deep)"

/-- Parse a JSON string and `verifySilo` it. -/
def verifySiloJson (s : String) : Except String VerifiedSilo := do
  let j ← Json.parse s
  let c ← fromJson? (α := SiloLit) j
  verifySilo c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringSilo

open Englib.Run Englib.Cert

/-- Checks `silo-pressure` certificates. -/
def checkSilo : KindCheck := .simple fun contents => do
  let V ← verifySiloJson contents
  pure ("pressure-ok",
    s!"  (at most " ++
      s!"{showShort (V.w / V.k * (1 - ExpBounds.expLo (-(V.k * V.z))) / 1000)} kPa; ",
    ["Janssen's model: k from wall friction, pressure ratio and radius",
      "filling only: discharge pressures are higher and come from the code that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "silo-pressure", check := checkSilo }]

end Englib.Cert.Kinds.OtherEngineeringSilo
