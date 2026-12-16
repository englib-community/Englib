/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.StressShielding

/-!
# Stress shielding certificates (JSON)

An `implant-share` certificate claims that a bone with an implant alongside still carries at least a
share of the load (`Englib.Biomedical.StressShielding`): parallel members share the load in
proportion to `E A`, and a stiffer implant takes more.

```json
{ "kind": "implant-share", "implantModulus": {...}, "implantArea": {...}, "boneModulus": {...},
  "boneArea": {...}, "minBoneShare": {...} }
```

Units: one modulus unit and one area unit.

## Main definitions

* `Cert.ImplantShareLit`, `Cert.VerifiedImplantShare`, `Cert.verifyImplantShareJson`.

## Main statements

* `Cert.VerifiedImplantShare.bone_ge`: **the bone carries at least the share claimed**.

## Tags

certificate, JSON, stress shielding, implant, bone
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ImplantShareLit where
  /-- Must be `"implant-share"`. -/
  kind : String
  /-- Modulus of the implant. -/
  implantModulus : RatLit
  /-- Section of the implant. -/
  implantArea : RatLit
  /-- Modulus of the bone. -/
  boneModulus : RatLit
  /-- Section of the bone. -/
  boneArea : RatLit
  /-- Smallest share claimed for the bone. -/
  minBoneShare : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive stiffnesses and the bone's share at least the claim. -/
def ImplantShareCheck (Ei Ai Eb Ab b : ℚ) : Prop :=
  0 < Ei * Ai ∧ 0 < Eb * Ab ∧ b ≤ 1 - StressShielding.implantShare Ei Ai Eb Ab

instance (Ei Ai Eb Ab b : ℚ) : Decidable (ImplantShareCheck Ei Ai Eb Ab b) := by
  unfold ImplantShareCheck; infer_instance

/-- A verified `implant-share` certificate. -/
structure VerifiedImplantShare where
  /-- Modulus of the implant. -/
  Ei : ℚ
  /-- Section of the implant. -/
  Ai : ℚ
  /-- Modulus of the bone. -/
  Eb : ℚ
  /-- Section of the bone. -/
  Ab : ℚ
  /-- Smallest share claimed for the bone. -/
  b : ℚ
  /-- **Proof** of the check. -/
  ok : ImplantShareCheck Ei Ai Eb Ab b

/-- **The bone carries at least the share claimed**, `Eb Ab / (Ei Ai + Eb Ab)`. -/
theorem VerifiedImplantShare.bone_ge (V : VerifiedImplantShare) :
    V.b ≤ V.Eb * V.Ab / (V.Ei * V.Ai + V.Eb * V.Ab) := by
  obtain ⟨hi, hb, h⟩ := V.ok
  rwa [StressShielding.boneShare (by linarith)] at h

/-- Validate a raw `implant-share` certificate. -/
def verifyImplantShare (cert : ImplantShareLit) : Except String VerifiedImplantShare := do
  unless cert.kind = "implant-share" do
    throw s!"kind: expected \"implant-share\", got \"{cert.kind}\""
  checkVector "data" #[cert.implantModulus, cert.implantArea, cert.boneModulus, cert.boneArea,
    cert.minBoneShare] 5
  let Ei := cert.implantModulus.toRat
  let Ai := cert.implantArea.toRat
  let Eb := cert.boneModulus.toRat
  let Ab := cert.boneArea.toRat
  let b := cert.minBoneShare.toRat
  if hok : ImplantShareCheck Ei Ai Eb Ab b then
    pure ⟨Ei, Ai, Eb, Ab, b, hok⟩
  else
    unless decide (0 < Ei * Ai ∧ 0 < Eb * Ab) do throw "moduli and areas: must be positive"
    throw s!"bone share: {showShort ((1 - StressShielding.implantShare Ei Ai Eb Ab) * 100)}%, less \
      than the {showShort (b * 100)}% claimed. A less stiff implant leaves the bone more"

/-- Parse a JSON string and `verifyImplantShare` it. -/
def verifyImplantShareJson (s : String) : Except String VerifiedImplantShare := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ImplantShareLit) j
  verifyImplantShare cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalImplantShare

open Englib.Run Englib.Cert

/-- Checks `implant-share` certificates. -/
def checkImplantShare : KindCheck := .simple fun contents => do
  let V ← verifyImplantShareJson contents
  pure ("share-ok",
    s!"  (bone {showShort ((1 - StressShielding.implantShare V.Ei V.Ai V.Eb V.Ab) * 100)}%; ",
    ["members bonded side by side and strained alike under an axial load",
      "how much load a bone needs to keep its mass is a clinical question, not this check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "implant-share", check := checkImplantShare }]

end Englib.Cert.Kinds.BiomedicalImplantShare
