/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.SizeEffects

/-!
# Confinement energy certificates (JSON)

A `confinement-energy` certificate claims that a level of a particle in a box is at most an energy,
and so in any wider box (`Englib.Nanotechnology.SizeEffects`): `n² h² / (8 m L²)`. Planck's constant
is an input carried in the certificate.

```json
{ "kind": "confinement-energy", "planck": {...}, "mass": {...}, "width": {...}, "level": 1,
  "maxEnergy": {...} }
```

Units: J·s, kg, m, J.

## Main definitions

* `Cert.ConfinementEnergyLit`, `Cert.VerifiedConfinementEnergy`, `Cert.verifyConfinementEnergyJson`.

## Main statements

* `Cert.VerifiedConfinementEnergy.within`: **the level is at most the energy claimed**.

## Tags

certificate, JSON, quantum confinement, particle in a box, quantum dot
-/

@[expose] public section

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ConfinementEnergyLit where
  /-- Must be `"confinement-energy"`. -/
  kind : String
  /-- Planck's constant (J·s). -/
  planck : RatLit
  /-- Particle mass (kg). -/
  mass : RatLit
  /-- Box width (m). -/
  width : RatLit
  /-- Level, from 1. -/
  level : Nat
  /-- Largest energy claimed (J). -/
  maxEnergy : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: nonzero `h`, positive mass and width, level from 1, energy at most the claim. -/
def ConfinementEnergyCheck (h m L : ℚ) (n : ℕ) (E : ℚ) : Prop :=
  h ≠ 0 ∧ 0 < m ∧ 0 < L ∧ 1 ≤ n ∧ (n : ℚ) ^ 2 * h ^ 2 / (8 * m * L ^ 2) ≤ E

instance (h m L : ℚ) (n : ℕ) (E : ℚ) : Decidable (ConfinementEnergyCheck h m L n E) := by
  unfold ConfinementEnergyCheck; infer_instance

/-- A verified `confinement-energy` certificate. -/
structure VerifiedConfinementEnergy where
  /-- Planck's constant (J·s). -/
  h : ℚ
  /-- Particle mass (kg). -/
  m : ℚ
  /-- Box width (m). -/
  L : ℚ
  /-- Level, from 1. -/
  n : ℕ
  /-- Largest energy claimed (J). -/
  E : ℚ
  /-- **Proof** of the check. -/
  ok : ConfinementEnergyCheck h m L n E

/-- **The level is at most the energy claimed**, in this box and any wider one. -/
theorem VerifiedConfinementEnergy.within (V : VerifiedConfinementEnergy) {L' : ℝ}
    (h : (V.L : ℝ) ≤ L') : Nano.boxEnergy V.h V.m L' V.n ≤ V.E := by
  obtain ⟨hh, hm, hL, hn, hE⟩ := V.ok
  have a : (((V.n : ℚ) ^ 2 * V.h ^ 2 / (8 * V.m * V.L ^ 2) : ℚ) : ℝ) ≤ (V.E : ℝ) := by
    exact_mod_cast hE
  push_cast at a
  have b : Nano.boxEnergy V.h V.m V.L V.n ≤ V.E := by unfold Nano.boxEnergy; exact a
  rcases h.lt_or_eq with h | h
  · exact (Nano.boxEnergy_lt (by exact_mod_cast hh) (by exact_mod_cast hm)
      (by exact_mod_cast hL) h hn).le.trans b
  · rw [← h]; exact b

/-- Validate a raw `confinement-energy` certificate. -/
def verifyConfinementEnergy (cert : ConfinementEnergyLit) :
    Except String VerifiedConfinementEnergy := do
  unless cert.kind = "confinement-energy" do
    throw s!"kind: expected \"confinement-energy\", got \"{cert.kind}\""
  checkVector "data" #[cert.planck, cert.mass, cert.width, cert.maxEnergy] 4
  let h := cert.planck.toRat
  let m := cert.mass.toRat
  let L := cert.width.toRat
  let n := cert.level
  let E := cert.maxEnergy.toRat
  if hok : ConfinementEnergyCheck h m L n E then
    pure ⟨h, m, L, n, E, hok⟩
  else
    unless decide (h ≠ 0) do throw "planck: must not be zero"
    unless decide (0 < m ∧ 0 < L) do throw "mass, width: must be positive"
    unless decide (1 ≤ n) do throw "level: from 1"
    throw s!"energy: {showShort ((n : ℚ) ^ 2 * h ^ 2 / (8 * m * L ^ 2))} J, above the \
      {showShort E} J claimed. A wider box lowers it"

/-- Parse a JSON string and `verifyConfinementEnergy` it. -/
def verifyConfinementEnergyJson (s : String) : Except String VerifiedConfinementEnergy := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ConfinementEnergyLit) j
  verifyConfinementEnergy cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyConfinementEnergy

open Lean Englib.Cert

/-- Checks `confinement-energy` certificates. -/
def checkConfinementEnergy : KindCheck := .simple fun contents => do
  let V ← verifyConfinementEnergyJson contents
  pure ("within",
    s!"  ({showShort ((V.n : ℚ) ^ 2 * V.h ^ 2 / (8 * V.m * V.L ^ 2))} J; ",
    ["an infinitely deep one-dimensional box: real wells are finite",
      "the particle mass is the effective mass in the material, an input"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "confinement-energy", check := checkConfinementEnergy }]

end Englib.Cert.Kinds.NanotechnologyConfinementEnergy
