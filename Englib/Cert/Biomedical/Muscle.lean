/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Biomechanics

/-!
# Muscle force certificates (JSON)

A `muscle-force` certificate claims that holding a weight `W` at the distance `b` from a joint, with
a muscle attached at the distance `a`, needs at most a given muscle force
(`Englib.Biomedical.Biomechanics`): the balance of turning gives `M = W b / a`, and the joint then
carries `M − W`.

```json
{ "kind": "muscle-force", "weight": {...}, "muscleArm": {...}, "loadArm": {...}, "maxMuscle":
  {...} }
```

Units: N, one length unit for both distances.

## Main definitions

* `Cert.MuscleLit`, `Cert.VerifiedMuscle`, `Cert.verifyMuscleJson`.

## Main statements

* `Cert.VerifiedMuscle.forces_le`: **every balance has a muscle force at most the claim**.

## Tags

certificate, JSON, biomechanics, lever, muscle force, joint force
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MuscleLit where
  /-- Must be `"muscle-force"`. -/
  kind : String
  /-- Weight held (N). -/
  weight : RatLit
  /-- Distance from the joint to the muscle. -/
  muscleArm : RatLit
  /-- Distance from the joint to the weight. -/
  loadArm : RatLit
  /-- Largest muscle force claimed (N). -/
  maxMuscle : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive muscle arm and `W b / a` at most the claim. -/
def MuscleCheck (W a b Mmax : ℚ) : Prop :=
  0 < a ∧ W * (b / a) ≤ Mmax

instance (W a b Mmax : ℚ) : Decidable (MuscleCheck W a b Mmax) := by
  unfold MuscleCheck; infer_instance

/-- A verified `muscle-force` certificate. -/
structure VerifiedMuscle where
  /-- Weight held (N). -/
  W : ℚ
  /-- Distance from the joint to the muscle. -/
  a : ℚ
  /-- Distance from the joint to the weight. -/
  b : ℚ
  /-- Largest muscle force claimed (N). -/
  Mmax : ℚ
  /-- **Proof** of the check. -/
  ok : MuscleCheck W a b Mmax

/-- **Every balance has a muscle force at most the claim**, and a joint force at most the claim
less the weight. -/
theorem VerifiedMuscle.forces_le (V : VerifiedMuscle) {M J : ℚ}
    (h : Biomechanics.IsHeld V.W V.a V.b M J) : M ≤ V.Mmax ∧ J ≤ V.Mmax - V.W := by
  have hM := h.muscle V.ok.1.ne'
  have hM' : M ≤ V.Mmax := hM ▸ V.ok.2
  exact ⟨hM', by linarith [h.force]⟩

/-- Validate a raw `muscle-force` certificate. -/
def verifyMuscle (c : MuscleLit) : Except String VerifiedMuscle := do
  unless c.kind = "muscle-force" do
    throw s!"kind: expected \"muscle-force\", got \"{c.kind}\""
  checkVector "data" #[c.weight, c.muscleArm, c.loadArm, c.maxMuscle] 4
  let W := c.weight.toRat
  let a := c.muscleArm.toRat
  let b := c.loadArm.toRat
  let Mmax := c.maxMuscle.toRat
  if h : MuscleCheck W a b Mmax then
    pure ⟨W, a, b, Mmax, h⟩
  else
    unless decide (0 < a) do throw "muscleArm: must be positive"
    let got := W * (b / a)
    throw s!"muscle: {showShort got} N needed, more than the {showShort Mmax} N claimed\
      {beyondText got Mmax}"

/-- Parse a JSON string and `verifyMuscle` it. -/
def verifyMuscleJson (s : String) : Except String VerifiedMuscle := do
  let j ← Json.parse s
  let c ← fromJson? (α := MuscleLit) j
  verifyMuscle c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalMuscle

open Englib.Run Englib.Cert

/-- Checks `muscle-force` certificates. -/
def checkMuscle : KindCheck := .simple fun contents => do
  let V ← verifyMuscleJson contents
  pure ("force-ok",
    s!"  ({showShort (V.W * (V.b / V.a))} N; ",
    ["a static lever: one muscle, forces parallel, no acceleration",
      "the weight of the forearm itself is part of W at its own arm only if included"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "muscle-force", check := checkMuscle }]

end Englib.Cert.Kinds.BiomedicalMuscle
