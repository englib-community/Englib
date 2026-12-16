/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Fluid.VortexShedding

/-!
# Vortex shedding certificates (JSON)

A `vortex-shedding` certificate claims that wind up to a given speed sheds vortices from a
cylinder (a chimney, a mast, a cable) at most at its natural frequency divided by a margin, so
that the structure is not set into resonance by vortex shedding
(`Englib.FluidThermal.Fluid.VortexShedding`):

```json
{ "kind": "vortex-shedding", "strouhal": {...}, "diameter": {...},
  "naturalFrequency": {...}, "maxWindSpeed": {...}, "margin": {...} }
```

Units: no unit (Strouhal number), m, Hz, m/s, no unit (at least 1).

## Main definitions

* `Cert.VortexLit`, `Cert.VerifiedVortex`, `Cert.verifyVortexJson`.

## Main statements

* `Cert.VerifiedVortex.frequency_le`: **at every wind speed up to the highest, the shedding
  frequency times the margin stays at most the natural frequency**.

## Tags

certificate, JSON, vortex shedding, Strouhal, resonance, wind
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure VortexLit where
  /-- Must be `"vortex-shedding"`. -/
  kind : String
  /-- Strouhal number of the shape. -/
  strouhal : RatLit
  /-- Diameter (m). -/
  diameter : RatLit
  /-- Lowest natural frequency of the structure (Hz). -/
  naturalFrequency : RatLit
  /-- Highest wind speed (m/s). -/
  maxWindSpeed : RatLit
  /-- Margin on the frequency (at least 1). -/
  margin : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive data, a margin of at least 1, and the highest wind times the margin at
most the critical speed. -/
def VortexCheck (St D fn U k : ℚ) : Prop :=
  0 < St ∧ 0 < D ∧ 0 < fn ∧ 1 ≤ k ∧ k * U ≤ VortexShedding.criticalSpeed fn D St

instance (St D fn U k : ℚ) : Decidable (VortexCheck St D fn U k) := by
  unfold VortexCheck; infer_instance

/-- A verified `vortex-shedding` certificate. -/
structure VerifiedVortex where
  /-- Strouhal number. -/
  St : ℚ
  /-- Diameter (m). -/
  D : ℚ
  /-- Natural frequency (Hz). -/
  fn : ℚ
  /-- Highest wind speed (m/s). -/
  U : ℚ
  /-- Margin. -/
  k : ℚ
  /-- **Proof** of the check. -/
  ok : VortexCheck St D fn U k

/-- **At every wind speed `u ≤ U`, the shedding frequency times the margin is at most the
natural frequency.** -/
theorem VerifiedVortex.frequency_le (V : VerifiedVortex) {u : ℚ} (hu : u ≤ V.U) :
    V.k * VortexShedding.frequency V.St u V.D ≤ V.fn := by
  obtain ⟨hS, hD, -, hk, h⟩ := V.ok
  have hk0 : 0 ≤ V.k := by linarith
  have a : V.k * u ≤ V.fn * V.D / V.St :=
    (mul_le_mul_of_nonneg_left hu hk0).trans (by simpa [VortexShedding.criticalSpeed] using h)
  unfold VortexShedding.frequency
  rw [le_div_iff₀ hS] at a
  rw [mul_div_assoc', div_le_iff₀ hD]
  linarith

/-- Validate a raw `vortex-shedding` certificate. -/
def verifyVortex (c : VortexLit) : Except String VerifiedVortex := do
  unless c.kind = "vortex-shedding" do
    throw s!"kind: expected \"vortex-shedding\", got \"{c.kind}\""
  checkVector "data" #[c.strouhal, c.diameter, c.naturalFrequency, c.maxWindSpeed, c.margin] 5
  let St := c.strouhal.toRat
  let D := c.diameter.toRat
  let fn := c.naturalFrequency.toRat
  let U := c.maxWindSpeed.toRat
  let k := c.margin.toRat
  if h : VortexCheck St D fn U k then
    pure ⟨St, D, fn, U, k, h⟩
  else
    unless decide (0 < St ∧ 0 < D ∧ 0 < fn) do
      throw "strouhal, diameter, naturalFrequency: must be positive"
    unless decide (1 ≤ k) do throw "margin: must be at least 1"
    let crit := VortexShedding.criticalSpeed fn D St
    throw s!"resonance: at {showShort crit} m/s the vortices are shed at the natural frequency \
      ({showShort fn} Hz); with the margin {showShort k}, the wind must stay below \
      {showShort (crit / k)} m/s, but it reaches {showShort U} m/s. A stiffer structure \
      (higher frequency), helical strakes or dampers are the usual answers"

/-- Parse a JSON string and `verifyVortex` it. -/
def verifyVortexJson (s : String) : Except String VerifiedVortex := do
  let j ← Json.parse s
  let c ← fromJson? (α := VortexLit) j
  verifyVortex c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalFluidVortexShedding

open Englib.Run Englib.Cert

/-- Checks `vortex-shedding` certificates. -/
def checkVortex : KindCheck := .simple fun contents => do
  let V ← verifyVortexJson contents
  pure ("no-resonance",
    s!"  (critical speed {showShort (VortexShedding.criticalSpeed V.fn V.D V.St)} m/s, " ++
      s!"wind up to {showShort V.U} m/s, margin {showShort V.k}; ",
    ["the Strouhal number of the shape at the Reynolds numbers of the wind",
      "the lowest natural frequency of the structure, from a model or a test",
      "higher modes and other wind effects (galloping, buffeting), not checked"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "vortex-shedding", check := checkVortex }]

end Englib.Cert.Kinds.FluidThermalFluidVortexShedding
