/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.UncertaintyBudget
public import Englib.Practice.CalibrationChain

/-!
# Calibration-chain certificates (JSON)

A `calibration-chain` certificate lists the steps from a reference standard down to the
instrument in use, and claims that at each step with a limit, the uncertainty built up so far is
within it.

```json
{ "kind": "calibration-chain", "unit": "mm", "coverage": {},
  "steps": [ { "name": "national standard", "u": {} },
             { "name": "workshop gauge block", "u": {}, "limit": {} } ] }
```

`u`: the standard uncertainty that step adds. `limit` (optional): the largest expanded
uncertainty allowed at that step.

## Main definitions

* `Cert.CalibrationChainLit`, `Cert.VerifiedCalibrationChain`,
  `Cert.verifyCalibrationChainJson`.

## Main statements

* `Cert.VerifiedCalibrationChain.within`: at each step with a limit, the expanded uncertainty is
  within it.

## Tags

certificate, JSON, calibration, traceability, measurement uncertainty
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One step (raw). -/
structure CalStepLit where
  /-- What is calibrated at this step. -/
  name : String
  /-- The standard uncertainty this step adds. -/
  u : RatLit
  /-- The largest expanded uncertainty allowed here, if any. -/
  limit : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure CalibrationChainLit where
  /-- Must be `"calibration-chain"`. -/
  kind : String
  /-- The unit. -/
  unit : String
  /-- The coverage factor (2 for about 95%). -/
  coverage : RatLit
  /-- The steps, from the reference down. -/
  steps : Array CalStepLit
  deriving FromJson, ToJson, Repr

/-- A verified calibration chain. -/
structure VerifiedCalibrationChain where
  /-- Number of steps. -/
  n : ℕ
  /-- What each step adds. -/
  s : ℕ → ℚ
  /-- Coverage factor. -/
  c : ℚ
  /-- Limits. -/
  limit : ℕ → Option ℚ
  /-- **Proof** of the check. -/
  ok : CalibrationChain.Check n s c limit
  /-- The report. -/
  text : String

/-- **At each step with a limit, the expanded uncertainty is within it.** -/
theorem VerifiedCalibrationChain.within (V : VerifiedCalibrationChain) {k : ℕ} (hk : k < V.n)
    {L : ℚ} (hL : V.limit k = some L) :
    (V.c : ℝ) * Real.sqrt (CalibrationChain.upTo V.s k) ≤ L :=
  CalibrationChain.step_within V.ok hk hL

/-- Validate a raw `calibration-chain` certificate. -/
def verifyCalibrationChain (c : CalibrationChainLit) :
    Except String VerifiedCalibrationChain := do
  unless c.kind = "calibration-chain" do
    throw s!"kind: expected \"calibration-chain\", got \"{c.kind}\""
  checkVector "coverage" #[c.coverage] 1
  let n := c.steps.size
  if n = 0 then throw "steps: none given"
  let k := c.coverage.toRat
  unless 0 ≤ k do throw "coverage: cannot be negative"
  for st in c.steps do
    checkVector st.name #[st.u] 1
    unless 0 ≤ st.u.toRat do throw s!"{st.name}: an uncertainty cannot be negative"
    if let some L := st.limit then
      checkVector st.name #[L] 1
      unless 0 ≤ L.toRat do throw s!"{st.name}: a limit cannot be negative"
  let sA := c.steps.map (·.u.toRat)
  let s : ℕ → ℚ := fun j => sA.getD j 0
  let limit : ℕ → Option ℚ := fun j => (c.steps.getD j default).limit.map (·.toRat)
  -- one pass: the sum of squares so far, the first step over its limit, the tightest step
  let mut sumSq : ℚ := 0
  let mut accA : Array ℚ := #[]
  let mut tight : Option (ℚ × String) := none
  for j in List.range n do
    let st := c.steps.getD j default
    let before := sumSq
    sumSq := sumSq + s j * s j
    accA := accA.push sumSq
    if let some (L : ℚ) := limit j then
      let U := k * budgetSqrtUp sumSq
      if L * L < k * k * sumSq then
        -- what this step alone would need, the earlier ones unchanged
        let room := (L / k) * (L / k) - before
        let fix := if k = 0 then "" else if room ≤ 0 then
            s!". The steps before it already use up the limit: calibrate against a better \
              reference, or shorten the chain"
          else s!". Fix: bring the uncertainty this step adds down to \
            {showShort (budgetSqrtDown room)} (now {showShort (s j)}), or use a better \
            reference before it"
        throw s!"at \"{st.name}\" (step {j + 1}), the expanded uncertainty is {showShort U} \
          {c.unit}, more than the {showShort L} {c.unit} allowed{beyondText U L}{fix}"
      -- the share of its limit each step uses; the largest is the closest to its limit
      let used := if L = 0 then 1 else U / L
      if (tight.map fun (q, _) => decide (q < used)).getD true then
        tight := some (used, s!"{st.name}, {showShort U} of the {showShort L} {c.unit} allowed \
          ({showShort (roundSig (used * 100) true)}% used)")
  let acc : ℕ → ℚ := fun j => accA.getD j 0
  if h : CalibrationChain.checkB n s k limit acc = true then
    let t := match tight with
      | some (_, txt) => s!"; closest to its limit: {txt}"
      | none => "; no step has a limit"
    pure ⟨n, s, k, limit, CalibrationChain.check_of_checkB h, s!"{n} steps, each within its \
      limit{t}; at the end of the chain: {showShort (k * budgetSqrtUp sumSq)} {c.unit}"⟩
  else throw "calibration-chain: the check does not close (a problem in the checker: please \
    report)"

/-- Parse a JSON string and `verifyCalibrationChain` it. -/
def verifyCalibrationChainJson (s : String) : Except String VerifiedCalibrationChain := do
  let j ← Json.parse s
  let c ← fromJson? (α := CalibrationChainLit) j
  verifyCalibrationChain c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeCalibrationChain

open Englib.Run Englib.Cert

/-- Checks `calibration-chain` certificates. -/
def checkCalibrationChain : KindCheck := .simple fun contents => do
  let V ← verifyCalibrationChainJson contents
  pure ("chain-within-limits", s!"  ({V.text}; ",
    ["each step's uncertainty (from its calibration certificate)", "the steps are \
      independent", "no step of the chain is left out"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "calibration-chain", check := checkCalibrationChain }]

end Englib.Cert.Kinds.PracticeCalibrationChain
