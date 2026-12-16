/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Savings

/-!
# Savings goal certificates (JSON)

A `savings-goal` certificate claims that a sum invested at a rate per period, compounded, reaches a
goal after a number of periods, and so at any higher rate (`Englib.Finance.Savings`): the sum
becomes `P (1 + r)ⁿ`, never less than with simple interest.

```json
{ "kind": "savings-goal", "principal": {...}, "rate": {...}, "periods": 1, "goal": {...} }
```

Units: one currency for the sum and the goal; the rate per period is a fraction.

## Main definitions

* `Cert.SavingsGoalLit`, `Cert.VerifiedSavingsGoal`, `Cert.verifySavingsGoalJson`.

## Main statements

* `Cert.VerifiedSavingsGoal.reached`: **the goal is reached**, at this rate and any higher one.

## Tags

certificate, JSON, compound interest, savings
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SavingsGoalLit where
  /-- Must be `"savings-goal"`. -/
  kind : String
  /-- Sum invested. -/
  principal : RatLit
  /-- Rate per period. -/
  rate : RatLit
  /-- Number of periods. -/
  periods : Nat
  /-- Goal. -/
  goal : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `goal ≤ P (1 + r)ⁿ`. -/
def SavingsGoalCheck (P r : ℚ) (n : ℕ) (goal : ℚ) : Prop :=
  0 ≤ P ∧ 0 ≤ r ∧ goal ≤ Savings.compound P r n

instance (P r : ℚ) (n : ℕ) (goal : ℚ) : Decidable (SavingsGoalCheck P r n goal) := by
  unfold SavingsGoalCheck; infer_instance

/-- A verified `savings-goal` certificate. -/
structure VerifiedSavingsGoal where
  /-- Sum invested. -/
  P : ℚ
  /-- Rate per period. -/
  r : ℚ
  /-- Number of periods. -/
  n : ℕ
  /-- Goal. -/
  goal : ℚ
  /-- **Proof** of the check. -/
  ok : SavingsGoalCheck P r n goal

/-- **The goal is reached**, at this rate and any higher one. -/
theorem VerifiedSavingsGoal.reached (V : VerifiedSavingsGoal) {r' : ℚ} (h : V.r ≤ r') :
    V.goal ≤ Savings.compound V.P r' V.n :=
  V.ok.2.2.trans (Savings.compound_mono V.ok.1 V.ok.2.1 h V.n)

/-- Validate a raw `savings-goal` certificate. -/
def verifySavingsGoal (c : SavingsGoalLit) : Except String VerifiedSavingsGoal := do
  unless c.kind = "savings-goal" do
    throw s!"kind: expected \"savings-goal\", got \"{c.kind}\""
  checkVector "data" #[c.principal, c.rate, c.goal] 3
  let P := c.principal.toRat
  let r := c.rate.toRat
  let n := c.periods
  let goal := c.goal.toRat
  if h : SavingsGoalCheck P r n goal then
    pure ⟨P, r, n, goal, h⟩
  else
    unless decide (0 ≤ P ∧ 0 ≤ r) do throw "principal, rate: must not be negative"
    let got := Savings.compound P r n
    throw s!"savings: {showShort got} after {n} periods, short of the goal of {showShort goal}\
      {beyondText got goal}"

/-- Parse a JSON string and `verifySavingsGoal` it. -/
def verifySavingsGoalJson (s : String) : Except String VerifiedSavingsGoal := do
  let j ← Json.parse s
  let c ← fromJson? (α := SavingsGoalLit) j
  verifySavingsGoal c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceSavingsGoal

open Englib.Run Englib.Cert

/-- Checks `savings-goal` certificates. -/
def checkSavingsGoal : KindCheck := .simple fun contents => do
  let V ← verifySavingsGoalJson contents
  pure ("goal-reached",
    s!"  ({showShort (Savings.compound V.P V.r V.n)} after {V.n} periods; ",
    ["a constant rate, compounded each period, with no fees or taxes",
      "no withdrawals or further deposits"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "savings-goal", check := checkSavingsGoal }]

end Englib.Cert.Kinds.FinanceSavingsGoal
