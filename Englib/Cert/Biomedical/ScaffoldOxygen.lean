/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.ScaffoldOxygen

/-!
# Scaffold certificates (JSON)

A `scaffold` certificate claims that oxygen reaches every cell of a tissue scaffold fed from one
face: the level stays at or above zero through the whole thickness.

```json
{ "kind": "scaffold", "surface": {}, "consumption": {}, "diffusivity": {}, "thickness": {} }
```

Units: consistent units, for example mol/m³ (level), mol/(m³·s) (consumption), m²/s (diffusivity),
m (thickness). Steady state, constant consumption, far face sealed.

## Main definitions

* `Cert.ScaffoldLit`, `Cert.VerifiedScaffold`, `Cert.verifyScaffoldJson`.

## Main statements

* `Cert.VerifiedScaffold.oxygen_everywhere`: **the oxygen level is not negative at any depth**.

## Tags

certificate, JSON, tissue engineering, oxygen
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ScaffoldLit where
  /-- Must be `"scaffold"`. -/
  kind : String
  /-- Oxygen level at the open face. -/
  surface : RatLit
  /-- Consumption rate. -/
  consumption : RatLit
  /-- Diffusivity. -/
  diffusivity : RatLit
  /-- Thickness. -/
  thickness : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `scaffold` certificate. -/
structure VerifiedScaffold where
  /-- Oxygen level at the open face. -/
  C₀ : ℚ
  /-- Consumption rate. -/
  Q : ℚ
  /-- Diffusivity. -/
  D : ℚ
  /-- Thickness. -/
  L : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < Q ∧ 0 < D ∧ L ^ 2 ≤ 2 * D * C₀ / Q

/-- **The oxygen level is not negative at any depth.** -/
theorem VerifiedScaffold.oxygen_everywhere (V : VerifiedScaffold) (x : ℚ) :
    0 ≤ ScaffoldOxygen.level V.C₀ V.Q V.D V.L x :=
  (ScaffoldOxygen.all_nonneg_iff V.ok.1 V.ok.2.1).2 V.ok.2.2 x

/-- How many times the oxygen the cells use exceeds what diffusion brings to the middle
(`L² Q / (2 D C₀)`, at most 1 to pass), as a function of thickness, consumption, diffusivity
and surface oxygen, and those inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def scaffoldModel (C₀ Q D L : ℚ) : (Array ℚ → ℚ) × Array (String × ℚ) :=
  (fun xs => xs.getD 0 0 ^ 2 * xs.getD 1 0 / (2 * xs.getD 2 0 * xs.getD 3 0),
    #[("thickness", L), ("oxygen use", Q), ("diffusivity", D), ("oxygen at the surface", C₀)])

/-- Validate a raw `scaffold` certificate. -/
def verifyScaffold (c : ScaffoldLit) : Except String VerifiedScaffold := do
  unless c.kind = "scaffold" do throw s!"kind: expected \"scaffold\", got \"{c.kind}\""
  checkVector "data" #[c.surface, c.consumption, c.diffusivity, c.thickness] 4
  let C₀ := c.surface.toRat
  let Q := c.consumption.toRat
  let D := c.diffusivity.toRat
  let L := c.thickness.toRat
  if h : 0 < Q ∧ 0 < D ∧ L ^ 2 ≤ 2 * D * C₀ / Q then
    pure ⟨C₀, Q, D, L, h⟩
  else
    unless decide (0 < Q ∧ 0 < D) do throw "consumption, diffusivity: must be positive"
    let (f, xs) := scaffoldModel C₀ Q D L
    throw s!"oxygen runs out inside: the cells use {showShort (f (xs.map (·.2)))} \
      times what diffusion brings to the middle (at most 1 is allowed).\
      {adviseFail f xs 1 true}"

/-- Parse a JSON string and `verifyScaffold` it. -/
def verifyScaffoldJson (s : String) : Except String VerifiedScaffold := do
  let j ← Json.parse s
  let c ← fromJson? (α := ScaffoldLit) j
  verifyScaffold c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalScaffoldOxygen

open Englib.Run Englib.Cert

/-- Checks `scaffold` certificates. -/
def checkScaffold : KindCheck := .simple fun contents => do
  let V ← verifyScaffoldJson contents
  pure ("oxygen-everywhere",
    s!"  ({showShort V.L} m thick; {(fun (f, xs) => adviseOk f xs 1 true
      "oxygen need over supply") (scaffoldModel V.C₀ V.Q V.D V.L)}; ",
    ["oxygen consumption of the cells", "diffusivity in the scaffold"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "scaffold", check := checkScaffold }]

end Englib.Cert.Kinds.BiomedicalScaffoldOxygen
