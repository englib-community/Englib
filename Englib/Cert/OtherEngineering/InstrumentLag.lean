/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Instrument
public import Englib.Core.Elementary.Exp

/-!
# Instrument lag certificates (JSON)

An `instrument-lag` certificate claims that a first-order instrument (a thermometer, a pressure
gauge with a damper) reads within a tolerance of a steady value after a waiting time, and at every
later time, whatever it read at the start within a given error
(`Englib.OtherEngineering.Instrument`): the error shrinks as `e^(−t/τ)`. The checker bounds the
exponential exactly.

```json
{ "kind": "instrument-lag", "timeConstant": {...}, "initialError": {...}, "time": {...},
  "tolerance": {...} }
```

Units: one time unit for `τ` and `t`; the measured unit for the errors.

## Main definitions

* `Cert.InstrumentLagLit`, `Cert.VerifiedInstrumentLag`, `Cert.verifyInstrumentLagJson`.

## Main statements

* `Cert.VerifiedInstrumentLag.within`: **every lagging reading is within the tolerance** after
  the wait and at every later time.

## Tags

certificate, JSON, instrument lag, time constant, first-order
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure InstrumentLagLit where
  /-- Must be `"instrument-lag"`. -/
  kind : String
  /-- Time constant of the instrument. -/
  timeConstant : RatLit
  /-- Largest error at the start. -/
  initialError : RatLit
  /-- Waiting time. -/
  time : RatLit
  /-- Largest error claimed after the wait. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive time constant, non-negative wait and error, and `e₀ e^(−t/τ) ≤ tol`
through an upper bound of the exponential. -/
def InstrumentLagCheck (tau e0 t tol : ℚ) : Prop :=
  0 < tau ∧ 0 ≤ t ∧ 0 ≤ e0 ∧ e0 * ExpBounds.expHi (-(t / tau)) ≤ tol

instance (tau e0 t tol : ℚ) : Decidable (InstrumentLagCheck tau e0 t tol) := by
  unfold InstrumentLagCheck; infer_instance

/-- A verified `instrument-lag` certificate. -/
structure VerifiedInstrumentLag where
  /-- Time constant of the instrument. -/
  tau : ℚ
  /-- Largest error at the start. -/
  e0 : ℚ
  /-- Waiting time. -/
  t : ℚ
  /-- Largest error claimed after the wait. -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : InstrumentLagCheck tau e0 t tol

/-- **Every lagging reading is within the tolerance** after the wait and at every later time. -/
theorem VerifiedInstrumentLag.within (V : VerifiedInstrumentLag) {x : ℝ} {y : ℝ → ℝ}
    (hy : Instrument.IsLagging V.tau x y) (h0 : |y 0 - x| ≤ V.e0) {s : ℝ} (hs : (V.t : ℝ) ≤ s) :
    |y s - x| ≤ V.tol := by
  obtain ⟨hτ, ht, he, hc⟩ := V.ok
  have hτ' : (0 : ℝ) < V.tau := by exact_mod_cast hτ
  have he' : (0 : ℝ) ≤ V.e0 := by exact_mod_cast he
  have e1 := ExpBounds.le_expHi (-(V.t / V.tau))
  have hc' : ((V.e0 * ExpBounds.expHi (-(V.t / V.tau)) : ℚ) : ℝ) ≤ (V.tol : ℝ) := by
    exact_mod_cast hc
  push_cast at e1 hc'
  rw [hy.eq hτ'.ne' s, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmono : Real.exp (-(s / V.tau)) ≤ Real.exp (-(V.t / V.tau)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hs hτ'.le))
  calc |y 0 - x| * Real.exp (-(s / V.tau)) ≤ V.e0 * Real.exp (-(V.t / V.tau)) :=
        mul_le_mul h0 hmono (Real.exp_pos _).le he'
    _ ≤ V.e0 * ExpBounds.expHi (-(V.t / V.tau)) := mul_le_mul_of_nonneg_left e1 he'
    _ ≤ V.tol := hc'

/-- Validate a raw `instrument-lag` certificate. -/
def verifyInstrumentLag (cert : InstrumentLagLit) : Except String VerifiedInstrumentLag := do
  unless cert.kind = "instrument-lag" do
    throw s!"kind: expected \"instrument-lag\", got \"{cert.kind}\""
  checkVector "data" #[cert.timeConstant, cert.initialError, cert.time, cert.tolerance] 4
  let tau := cert.timeConstant.toRat
  let e0 := cert.initialError.toRat
  let t := cert.time.toRat
  let tol := cert.tolerance.toRat
  if hok : InstrumentLagCheck tau e0 t tol then
    pure ⟨tau, e0, t, tol, hok⟩
  else
    unless decide (0 < tau) do throw "timeConstant: must be positive"
    unless decide (0 ≤ t ∧ 0 ≤ e0) do throw "time, initialError: must not be negative"
    throw s!"lag: the error may still be {showShort (e0 * ExpBounds.expLo (-(t / tau)))} after \
      {showShort t}, more than the {showShort tol} claimed. Wait longer"

/-- Parse a JSON string and `verifyInstrumentLag` it. -/
def verifyInstrumentLagJson (s : String) : Except String VerifiedInstrumentLag := do
  let j ← Json.parse s
  let cert ← fromJson? (α := InstrumentLagLit) j
  verifyInstrumentLag cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringInstrumentLag

open Englib.Run Englib.Cert

/-- Checks `instrument-lag` certificates. -/
def checkInstrumentLag : KindCheck := .simple fun contents => do
  let V ← verifyInstrumentLagJson contents
  pure ("settled",
    s!"  (error at most {showShort (V.e0 * ExpBounds.expHi (-(V.t / V.tau)))}; ",
    ["a first-order instrument and a steady value: a changing value leaves a lag error",
      "the time constant at the conditions of use (flow, immersion)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "instrument-lag", check := checkInstrumentLag }]

end Englib.Cert.Kinds.OtherEngineeringInstrumentLag
