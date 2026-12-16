/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp
public import Englib.IndustrialBiotech.EnzymeStability

/-!
# Enzyme stability certificates (JSON)

An `enzyme-activity` certificate claims that an enzyme keeps at least an activity after a time, and
at every earlier time (`Englib.IndustrialBiotech.EnzymeStability`): `A₀ e^(−k t)`, with the
exponential bounded exactly.

```json
{ "kind": "enzyme-activity", "initial": {...}, "rate": {...}, "time": {...}, "minActivity": {...}
  }
```

Units: activity units, 1/h, h.

## Main definitions

* `Cert.EnzymeActivityLit`, `Cert.VerifiedEnzymeActivity`, `Cert.verifyEnzymeActivityJson`.

## Main statements

* `Cert.VerifiedEnzymeActivity.keeps`: **the enzyme keeps at least the activity claimed**.

## Tags

certificate, JSON, enzyme, stability, inactivation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EnzymeActivityLit where
  /-- Must be `"enzyme-activity"`. -/
  kind : String
  /-- Initial activity. -/
  initial : RatLit
  /-- Inactivation rate (1/h). -/
  rate : RatLit
  /-- Time (h). -/
  time : RatLit
  /-- Smallest activity claimed. -/
  minActivity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: data not negative and the lower bound of the activity at least the claim. -/
def EnzymeActivityCheck (A0 k t Amin : ℚ) : Prop :=
  0 ≤ A0 ∧ 0 ≤ k ∧ Amin ≤ A0 * ExpBounds.expLo (-(k * t))

instance (A0 k t Amin : ℚ) : Decidable (EnzymeActivityCheck A0 k t Amin) := by
  unfold EnzymeActivityCheck; infer_instance

/-- A verified `enzyme-activity` certificate. -/
structure VerifiedEnzymeActivity where
  /-- Initial activity. -/
  A0 : ℚ
  /-- Inactivation rate (1/h). -/
  k : ℚ
  /-- Time (h). -/
  t : ℚ
  /-- Smallest activity claimed. -/
  Amin : ℚ
  /-- **Proof** of the check. -/
  ok : EnzymeActivityCheck A0 k t Amin

/-- **The enzyme keeps at least the activity claimed**, at this time and every earlier one. -/
theorem VerifiedEnzymeActivity.keeps (V : VerifiedEnzymeActivity) {t' : ℝ} (h : t' ≤ (V.t : ℝ)) :
    (V.Amin : ℝ) ≤ EnzymeStability.activity V.A0 V.k t' := by
  obtain ⟨hA, hk, hle⟩ := V.ok
  have e := ExpBounds.expLo_le (-(V.k * V.t))
  push_cast at e
  have hA' : (0 : ℝ) ≤ V.A0 := by exact_mod_cast hA
  have h2 : ((V.Amin : ℚ) : ℝ) ≤ ((V.A0 * ExpBounds.expLo (-(V.k * V.t)) : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have h3 : (V.Amin : ℝ) ≤ EnzymeStability.activity V.A0 V.k V.t := by
    unfold EnzymeStability.activity
    exact h2.trans (mul_le_mul_of_nonneg_left e hA')
  exact h3.trans (EnzymeStability.activity_anti hA' (by exact_mod_cast hk) h)

/-- Validate a raw `enzyme-activity` certificate. -/
def verifyEnzymeActivity (cert : EnzymeActivityLit) : Except String VerifiedEnzymeActivity := do
  unless cert.kind = "enzyme-activity" do
    throw s!"kind: expected \"enzyme-activity\", got \"{cert.kind}\""
  checkVector "data" #[cert.initial, cert.rate, cert.time, cert.minActivity] 4
  let A0 := cert.initial.toRat
  let k := cert.rate.toRat
  let t := cert.time.toRat
  let Amin := cert.minActivity.toRat
  if hok : EnzymeActivityCheck A0 k t Amin then
    pure ⟨A0, k, t, Amin, hok⟩
  else
    unless decide (0 ≤ A0 ∧ 0 ≤ k) do throw "initial, rate: must not be negative"
    throw s!"activity: about {showShort (A0 * ExpBounds.expLo (-(k * t)))} left, less than the \
      {showShort Amin} claimed"

/-- Parse a JSON string and `verifyEnzymeActivity` it. -/
def verifyEnzymeActivityJson (s : String) : Except String VerifiedEnzymeActivity := do
  let j ← Json.parse s
  let cert ← fromJson? (α := EnzymeActivityLit) j
  verifyEnzymeActivity cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechEnzymeStability

open Englib.Run Englib.Cert

/-- Checks `enzyme-activity` certificates. -/
def checkEnzymeActivity : KindCheck := .simple fun contents => do
  let V ← verifyEnzymeActivityJson contents
  pure ("keeps",
    s!"  (activity ≥ {showShort (V.A0 * ExpBounds.expLo (-(V.k * V.t)))}; ",
    ["first-order inactivation at one temperature: many enzymes decay in phases",
      "the rate measured under the process conditions"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "enzyme-activity", check := checkEnzymeActivity }]

end Englib.Cert.Kinds.IndustrialBiotechEnzymeStability
