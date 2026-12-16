/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Mechanostat

/-!
# Bone strain zone certificates (JSON)

A `bone-strain` certificate claims that a bone under a stress strains within the band where it is
maintained (`Englib.Biomedical.Mechanostat`): the strain is `σ / E`, and the zone is `0` below the
band, `1` inside it, `2` above. The band's ends are inputs carried in the certificate.

```json
{ "kind": "bone-strain", "stress": {...}, "modulus": {...}, "low": {...}, "high": {...} }
```

Units: one stress unit for `σ` and `E`; strains have none.

## Main definitions

* `Cert.BoneStrainLit`, `Cert.VerifiedBoneStrain`, `Cert.verifyBoneStrainJson`.

## Main statements

* `Cert.VerifiedBoneStrain.zone_eq`: **the strain is in the band**.

## Tags

certificate, JSON, mechanostat, bone, strain
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BoneStrainLit where
  /-- Must be `"bone-strain"`. -/
  kind : String
  /-- Stress in the bone. -/
  stress : RatLit
  /-- Modulus of the bone. -/
  modulus : RatLit
  /-- Lower end of the band. -/
  low : RatLit
  /-- Upper end of the band. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive modulus and the strain inside the band. -/
def BoneStrainCheck (s E lo hi : ℚ) : Prop :=
  0 < E ∧ lo ≤ Mechanostat.strain s E ∧ Mechanostat.strain s E ≤ hi

instance (s E lo hi : ℚ) : Decidable (BoneStrainCheck s E lo hi) := by
  unfold BoneStrainCheck; infer_instance

/-- A verified `bone-strain` certificate. -/
structure VerifiedBoneStrain where
  /-- Stress in the bone. -/
  s : ℚ
  /-- Modulus of the bone. -/
  E : ℚ
  /-- Lower end of the band. -/
  lo : ℚ
  /-- Upper end of the band. -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : BoneStrainCheck s E lo hi

/-- **The strain is in the band**: zone 1. -/
theorem VerifiedBoneStrain.zone_eq (V : VerifiedBoneStrain) :
    Mechanostat.zone V.lo V.hi (Mechanostat.strain V.s V.E) = 1 := by
  obtain ⟨_, h1, h2⟩ := V.ok
  unfold Mechanostat.zone
  split_ifs with a
  · exact absurd a (not_lt.2 h1)
  · rfl

/-- Validate a raw `bone-strain` certificate. -/
def verifyBoneStrain (cert : BoneStrainLit) : Except String VerifiedBoneStrain := do
  unless cert.kind = "bone-strain" do
    throw s!"kind: expected \"bone-strain\", got \"{cert.kind}\""
  checkVector "data" #[cert.stress, cert.modulus, cert.low, cert.high] 4
  let s := cert.stress.toRat
  let E := cert.modulus.toRat
  let lo := cert.low.toRat
  let hi := cert.high.toRat
  if hok : BoneStrainCheck s E lo hi then
    pure ⟨s, E, lo, hi, hok⟩
  else
    unless decide (0 < E) do throw "modulus: must be positive"
    let e := Mechanostat.strain s E
    throw s!"strain: {showShort e}, outside the band {showShort lo} to {showShort hi}"

/-- Parse a JSON string and `verifyBoneStrain` it. -/
def verifyBoneStrainJson (s : String) : Except String VerifiedBoneStrain := do
  let j ← Json.parse s
  let cert ← fromJson? (α := BoneStrainLit) j
  verifyBoneStrain cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalBoneStrain

open Englib.Run Englib.Cert

/-- Checks `bone-strain` certificates. -/
def checkBoneStrain : KindCheck := .simple fun contents => do
  let V ← verifyBoneStrainJson contents
  pure ("in-band",
    s!"  (strain {showShort (Mechanostat.strain V.s V.E)}; ",
    ["the band's ends come from the literature cited with them; they vary between bones",
      "a peak strain under the load case given; the history of loading matters too"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "bone-strain", check := checkBoneStrain }]

end Englib.Cert.Kinds.BiomedicalBoneStrain
