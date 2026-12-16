/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.FirstOrder
public import Englib.Core.Elementary.Exp

/-!
# First-order step response certificates (JSON)

A `step-response` certificate claims that a first-order process (a tank, a heater, a sensor) with
time constant `τ` has made at least a given share of its change a time `t` after a step, and at
every later time (`Englib.Chemical.FirstOrder`): the response is `G u (1 − e^(−t/τ))`. The checker
bounds the exponential exactly.

```json
{ "kind": "step-response", "gain": {...}, "step": {...}, "timeConstant": {...}, "time": {...},
  "share": {...} }
```

Units: one time unit for `τ` and `t`; the share is a fraction.

## Main definitions

* `Cert.StepResponseLit`, `Cert.VerifiedStepResponse`, `Cert.verifyStepResponseJson`.

## Main statements

* `Cert.VerifiedStepResponse.share_le`: **at least the share claimed of the change is made**,
  at this time and every later one.

## Tags

certificate, JSON, first-order, step response, time constant
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StepResponseLit where
  /-- Must be `"step-response"`. -/
  kind : String
  /-- Steady-state gain. -/
  gain : RatLit
  /-- Size of the input step. -/
  step : RatLit
  /-- Time constant. -/
  timeConstant : RatLit
  /-- Time after the step. -/
  time : RatLit
  /-- Smallest share of the final change claimed. -/
  share : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ G u`, a positive time constant, and `p ≤ 1 − e^(−t/τ)` through an upper
bound of the exponential. -/
def StepResponseCheck (G u tau t p : ℚ) : Prop :=
  0 ≤ G * u ∧ 0 < tau ∧ p ≤ 1 - ExpBounds.expHi (-(t / tau))

instance (G u tau t p : ℚ) : Decidable (StepResponseCheck G u tau t p) := by
  unfold StepResponseCheck; infer_instance

/-- A verified `step-response` certificate. -/
structure VerifiedStepResponse where
  /-- Steady-state gain. -/
  G : ℚ
  /-- Size of the input step. -/
  u : ℚ
  /-- Time constant. -/
  tau : ℚ
  /-- Time after the step. -/
  t : ℚ
  /-- Smallest share of the final change claimed. -/
  p : ℚ
  /-- **Proof** of the check. -/
  ok : StepResponseCheck G u tau t p

/-- **At least the share claimed of the change is made**, at this time and every later one. -/
theorem VerifiedStepResponse.share_le (V : VerifiedStepResponse) {s : ℝ} (hs : (V.t : ℝ) ≤ s) :
    (V.p : ℝ) * (V.G * V.u) ≤ FirstOrder.step V.G V.u V.tau s := by
  obtain ⟨hGu, hτ, h⟩ := V.ok
  have hGu' : (0 : ℝ) ≤ V.G * V.u := by exact_mod_cast hGu
  have hτ' : (0 : ℝ) < V.tau := by exact_mod_cast hτ
  have e := ExpBounds.le_expHi (-(V.t / V.tau))
  have h' : ((V.p : ℚ) : ℝ) ≤ ((1 - ExpBounds.expHi (-(V.t / V.tau)) : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at e h'
  have hp : (V.p : ℝ) ≤ 1 - Real.exp (-(V.t / V.tau)) := by linarith
  refine le_trans ?_ (FirstOrder.step_mono hGu' hτ' hs)
  unfold FirstOrder.step
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hp hGu'

/-- Validate a raw `step-response` certificate. -/
def verifyStepResponse (c : StepResponseLit) : Except String VerifiedStepResponse := do
  unless c.kind = "step-response" do
    throw s!"kind: expected \"step-response\", got \"{c.kind}\""
  checkVector "data" #[c.gain, c.step, c.timeConstant, c.time, c.share] 5
  let G := c.gain.toRat
  let u := c.step.toRat
  let tau := c.timeConstant.toRat
  let t := c.time.toRat
  let p := c.share.toRat
  if h : StepResponseCheck G u tau t p then
    pure ⟨G, u, tau, t, p, h⟩
  else
    unless decide (0 ≤ G * u) do throw "gain, step: their product must not be negative"
    unless decide (0 < tau) do throw "timeConstant: must be positive"
    let got := 1 - ExpBounds.expHi (-(t / tau))
    throw s!"response: at least {showShort (got * 100)}% of the change is shown at \
      {showShort t}, less than the {showShort (p * 100)}% claimed. Waiting longer helps"

/-- Parse a JSON string and `verifyStepResponse` it. -/
def verifyStepResponseJson (s : String) : Except String VerifiedStepResponse := do
  let j ← Json.parse s
  let c ← fromJson? (α := StepResponseLit) j
  verifyStepResponse c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalStepResponse

open Englib.Run Englib.Cert

/-- Checks `step-response` certificates. -/
def checkStepResponse : KindCheck := .simple fun contents => do
  let V ← verifyStepResponseJson contents
  pure ("share-reached",
    s!"  (at least {showShort ((1 - ExpBounds.expHi (-(V.t / V.tau))) * 100)}%; ",
    ["a first-order process with no dead time, starting at rest",
      "time constant identified for this operating point"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "step-response", check := checkStepResponse }]

end Englib.Cert.Kinds.ChemicalStepResponse
