/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Elasticity

/-!
# Elastic strain certificates (JSON)

An `elastic-strain` certificate claims that a linear elastic material under three principal stresses
strains at most a value in each direction, and stores no negative energy
(`Englib.Materials.Elasticity`, Hooke's law): `ε₁ = (σ₁ − ν (σ₂ + σ₃)) / E`.

```json
{ "kind": "elastic-strain", "modulus": {...}, "poisson": {...}, "stress1": {...}, "stress2":
  {...}, "stress3": {...}, "maxStrain": {...} }
```

Units: one stress unit for `E` and the stresses; strains have none.

## Main definitions

* `Cert.ElasticStrainLit`, `Cert.VerifiedElasticStrain`, `Cert.verifyElasticStrainJson`.

## Main statements

* `Cert.VerifiedElasticStrain.strains`: **each strain is at most the claim in size**.

## Tags

certificate, JSON, Hooke's law, strain, Poisson's ratio
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ElasticStrainLit where
  /-- Must be `"elastic-strain"`. -/
  kind : String
  /-- Young's modulus. -/
  modulus : RatLit
  /-- Poisson's ratio. -/
  poisson : RatLit
  /-- First principal stress. -/
  stress1 : RatLit
  /-- Second principal stress. -/
  stress2 : RatLit
  /-- Third principal stress. -/
  stress3 : RatLit
  /-- Largest strain claimed. -/
  maxStrain : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive modulus, `−1 ≤ ν ≤ 1/2` and each strain at most the claim in size. -/
def ElasticStrainCheck (E nu s1 s2 s3 em : ℚ) : Prop :=
  0 < E ∧ -1 ≤ nu ∧ nu ≤ 1 / 2 ∧ |Elastic.strain E nu s1 s2 s3| ≤ em ∧
    |Elastic.strain E nu s2 s3 s1| ≤ em ∧ |Elastic.strain E nu s3 s1 s2| ≤ em

instance (E nu s1 s2 s3 em : ℚ) : Decidable (ElasticStrainCheck E nu s1 s2 s3 em) := by
  unfold ElasticStrainCheck; infer_instance

/-- A verified `elastic-strain` certificate. -/
structure VerifiedElasticStrain where
  /-- Young's modulus. -/
  E : ℚ
  /-- Poisson's ratio. -/
  nu : ℚ
  /-- First principal stress. -/
  s1 : ℚ
  /-- Second principal stress. -/
  s2 : ℚ
  /-- Third principal stress. -/
  s3 : ℚ
  /-- Largest strain claimed. -/
  em : ℚ
  /-- **Proof** of the check. -/
  ok : ElasticStrainCheck E nu s1 s2 s3 em

/-- **Each strain is at most the claim in size**, and the stored energy is not negative. -/
theorem VerifiedElasticStrain.strains (V : VerifiedElasticStrain) :
    |Elastic.strain V.E V.nu V.s1 V.s2 V.s3| ≤ V.em ∧
      |Elastic.strain V.E V.nu V.s2 V.s3 V.s1| ≤ V.em ∧
      |Elastic.strain V.E V.nu V.s3 V.s1 V.s2| ≤ V.em ∧
      0 ≤ Elastic.energy V.E V.nu V.s1 V.s2 V.s3 := by
  obtain ⟨hE, h1, h2, a, b, c⟩ := V.ok
  exact ⟨a, b, c, Elastic.energy_nonneg hE h1 h2 _ _ _⟩

/-- Validate a raw `elastic-strain` certificate. -/
def verifyElasticStrain (cert : ElasticStrainLit) : Except String VerifiedElasticStrain := do
  unless cert.kind = "elastic-strain" do
    throw s!"kind: expected \"elastic-strain\", got \"{cert.kind}\""
  checkVector "data" #[cert.modulus, cert.poisson, cert.stress1, cert.stress2, cert.stress3,
    cert.maxStrain] 6
  let E := cert.modulus.toRat
  let nu := cert.poisson.toRat
  let s1 := cert.stress1.toRat
  let s2 := cert.stress2.toRat
  let s3 := cert.stress3.toRat
  let em := cert.maxStrain.toRat
  if hok : ElasticStrainCheck E nu s1 s2 s3 em then
    pure ⟨E, nu, s1, s2, s3, em, hok⟩
  else
    unless decide (0 < E) do throw "modulus: must be positive"
    unless decide (-1 ≤ nu ∧ nu ≤ 1 / 2) do throw "poisson: must be between -1 and 1/2"
    let e1 := Elastic.strain E nu s1 s2 s3
    let e2 := Elastic.strain E nu s2 s3 s1
    let e3 := Elastic.strain E nu s3 s1 s2
    throw s!"strains: {showShort e1}, {showShort e2}, {showShort e3}; one is larger than the \
      {showShort em} claimed"

/-- Parse a JSON string and `verifyElasticStrain` it. -/
def verifyElasticStrainJson (s : String) : Except String VerifiedElasticStrain := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ElasticStrainLit) j
  verifyElasticStrain cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsElasticStrain

open Englib.Run Englib.Cert

/-- Checks `elastic-strain` certificates. -/
def checkElasticStrain : KindCheck := .simple fun contents => do
  let V ← verifyElasticStrainJson contents
  pure ("strain-ok",
    s!"  (ε₁ {showShort (Elastic.strain V.E V.nu V.s1 V.s2 V.s3)}; ",
    ["linear, isotropic and elastic: yield, creep and anisotropy are other checks",
      "the stresses are principal stresses at the point checked"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "elastic-strain", check := checkElasticStrain }]

end Englib.Cert.Kinds.MaterialsElasticStrain
