/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Sqrt
public import Englib.Materials.Semiconductor

/-!
# Doped semiconductor carrier certificates (JSON)

A `carrier-density` certificate claims that a doped semiconductor has at least a density of
electrons (`Englib.Materials.Semiconductor`): with the net doping `N` and the intrinsic density `i`,
charge neutrality and mass action give `n = (N + √(N² + 4 i²)) / 2`, bounded here exactly.

```json
{ "kind": "carrier-density", "doping": {...}, "intrinsic": {...}, "minElectrons": {...} }
```

Units: one density unit (cm⁻³ or m⁻³).

## Main definitions

* `Cert.CarrierDensityLit`, `Cert.VerifiedCarrierDensity`, `Cert.verifyCarrierDensityJson`.

## Main statements

* `Cert.VerifiedCarrierDensity.electrons_ge`: **every equilibrium with this doping has at least
  the electrons claimed**.

## Tags

certificate, JSON, semiconductor, doping, carrier density
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CarrierDensityLit where
  /-- Must be `"carrier-density"`. -/
  kind : String
  /-- Net donor density. -/
  doping : RatLit
  /-- Intrinsic density. -/
  intrinsic : RatLit
  /-- Smallest electron density claimed. -/
  minElectrons : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the square root boxed and the lower end of the density at least the claim. -/
def CarrierDensityCheck (N ni nmin : ℚ) : Prop :=
  SqrtBounds.Box (N ^ 2 + 4 * ni ^ 2) (SqrtBounds.lo (N ^ 2 + 4 * ni ^ 2))
      (SqrtBounds.hi (N ^ 2 + 4 * ni ^ 2)) ∧
    nmin ≤ (N + SqrtBounds.lo (N ^ 2 + 4 * ni ^ 2)) / 2

instance (N ni nmin : ℚ) : Decidable (CarrierDensityCheck N ni nmin) := by
  unfold CarrierDensityCheck; infer_instance

/-- A verified `carrier-density` certificate. -/
structure VerifiedCarrierDensity where
  /-- Net donor density. -/
  N : ℚ
  /-- Intrinsic density. -/
  ni : ℚ
  /-- Smallest electron density claimed. -/
  nmin : ℚ
  /-- **Proof** of the check. -/
  ok : CarrierDensityCheck N ni nmin

/-- **Every equilibrium with this doping has at least the electrons claimed.** -/
theorem VerifiedCarrierDensity.electrons_ge (V : VerifiedCarrierDensity) {n p : ℝ}
    (h : Semiconductor.IsDoped V.N V.ni n p) : (V.nmin : ℝ) ≤ n := by
  obtain ⟨b, hle⟩ := V.ok
  have l := SqrtBounds.lo_le b
  push_cast at l
  have h2 : ((V.nmin : ℚ) : ℝ) ≤
      (((V.N + SqrtBounds.lo (V.N ^ 2 + 4 * V.ni ^ 2)) / 2 : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  rw [h.eq]
  linarith

/-- Validate a raw `carrier-density` certificate. -/
def verifyCarrierDensity (cert : CarrierDensityLit) : Except String VerifiedCarrierDensity := do
  unless cert.kind = "carrier-density" do
    throw s!"kind: expected \"carrier-density\", got \"{cert.kind}\""
  checkVector "data" #[cert.doping, cert.intrinsic, cert.minElectrons] 3
  let N := cert.doping.toRat
  let ni := cert.intrinsic.toRat
  let nmin := cert.minElectrons.toRat
  if hok : CarrierDensityCheck N ni nmin then
    pure ⟨N, ni, nmin, hok⟩
  else
    let q := N ^ 2 + 4 * ni ^ 2
    throw s!"electrons: about {showShort ((N + SqrtBounds.lo q) / 2)}, less than the \
      {showShort nmin} claimed"

/-- Parse a JSON string and `verifyCarrierDensity` it. -/
def verifyCarrierDensityJson (s : String) : Except String VerifiedCarrierDensity := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CarrierDensityLit) j
  verifyCarrierDensity cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsCarrierDensity

open Englib.Run Englib.Cert

/-- Checks `carrier-density` certificates. -/
def checkCarrierDensity : KindCheck := .simple fun contents => do
  let V ← verifyCarrierDensityJson contents
  pure ("electrons-ok",
    s!"  (n ≥ {showShort ((V.N + SqrtBounds.lo (V.N ^ 2 + 4 * V.ni ^ 2)) / 2)}; ",
    ["full ionisation and non-degenerate statistics",
      "the intrinsic density at the working temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "carrier-density", check := checkCarrierDensity }]

end Englib.Cert.Kinds.MaterialsCarrierDensity
