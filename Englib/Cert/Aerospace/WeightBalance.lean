/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.WeightBalance.Defs

/-!
# Weight and balance certificates (JSON)

A `weight-balance` certificate claims that a loaded aircraft is within its mass limit and that its
centre of gravity lies between the forward and aft limits.

```json
{ "kind": "weight-balance", "mass": [], "arm": [], "forward": {}, "aft": {}, "maxMass": {} }
```

Units: kg and m from the datum of the flight manual. One mass and one arm per item (empty
aircraft, crew, fuel, baggage). Only one axis; the limits come from the flight manual.

## Main definitions

* `Cert.WeightBalanceLit`, `Cert.VerifiedWeightBalance`, `Cert.verifyWeightBalanceJson`.

## Main statements

* `Cert.VerifiedWeightBalance.within`: **the mass and the centre of gravity are within the limits**.

## Tags

certificate, JSON, weight and balance, centre of gravity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WeightBalanceLit where
  /-- Must be `"weight-balance"`. -/
  kind : String
  /-- Mass of each item (kg). -/
  mass : Array RatLit
  /-- Arm of each item (m from the datum). -/
  arm : Array RatLit
  /-- Forward limit of the centre of gravity (m). -/
  forward : RatLit
  /-- Aft limit (m). -/
  aft : RatLit
  /-- Largest total mass (kg). -/
  maxMass : RatLit
  deriving FromJson, ToJson, Repr

/-- The check. -/
def WeightBalanceOk {n : Nat} (m x : Fin n → Rat) (a b M : Rat) : Prop :=
  (∀ i, 0 ≤ m i) ∧ 0 < WeightBalance.massQ m ∧ WeightBalance.massQ m ≤ M ∧
    a ≤ WeightBalance.cgQ m x ∧ WeightBalance.cgQ m x ≤ b

instance {n : Nat} (m x : Fin n → Rat) (a b M : Rat) : Decidable (WeightBalanceOk m x a b M) := by
  unfold WeightBalanceOk
  infer_instance

/-- A verified weight and balance certificate. -/
structure VerifiedWeightBalance where
  /-- Number of items. -/
  n : Nat
  /-- Masses. -/
  m : Fin n → Rat
  /-- Arms. -/
  x : Fin n → Rat
  /-- Forward limit. -/
  a : Rat
  /-- Aft limit. -/
  b : Rat
  /-- Largest mass. -/
  M : Rat
  /-- **Proof** of the check. -/
  ok : WeightBalanceOk m x a b M

/-- **The mass and the centre of gravity are within the limits.** -/
theorem VerifiedWeightBalance.within (V : VerifiedWeightBalance) :
    WeightBalance.massQ V.m ≤ V.M ∧ V.a ≤ WeightBalance.cgQ V.m V.x ∧
      WeightBalance.cgQ V.m V.x ≤ V.b :=
  ⟨V.ok.2.2.1, V.ok.2.2.2⟩

/-- Validate a raw `weight-balance` certificate. -/
def verifyWeightBalance (c : WeightBalanceLit) : Except String VerifiedWeightBalance := do
  unless c.kind = "weight-balance" do
    throw s!"kind: expected \"weight-balance\", got \"{c.kind}\""
  let n := c.mass.size
  if n = 0 then throw "mass: no item given"
  checkVector "mass" c.mass n
  checkVector "arm" c.arm n
  checkVector "limits" #[c.forward, c.aft, c.maxMass] 3
  let m : Fin n → Rat := fun i => vecEntry c.mass i
  let x : Fin n → Rat := fun i => vecEntry c.arm i
  let a := c.forward.toRat
  let b := c.aft.toRat
  let M := c.maxMass.toRat
  if h : WeightBalanceOk m x a b M then pure ⟨n, m, x, a, b, M, h⟩
  else
    unless decide (∀ i, 0 ≤ m i) do throw "mass: a mass is negative"
    let tot := WeightBalance.massQ m
    unless decide (0 < tot) do throw "mass: the total is zero"
    unless decide (tot ≤ M) do
      throw s!"the aircraft weighs {showDec tot 1} kg, more than {showDec M 1} kg\
        {beyondText tot M}. Fix: remove at least {showShort (tot - M)} kg"
    let g := WeightBalance.cgQ m x
    -- the shift needed, and the load moved one metre that gives it
    let (shift, way) := if g < a then (a - g, "back (aft)") else (g - b, "forward")
    throw s!"the centre of gravity is at {showDec g 3} m, outside {showDec a 3} to \
      {showDec b 3} m. Fix: move it {showShort shift} m {way}, for example by moving \
      {showShort (roundSig (tot * shift) true)} kg of load 1 m {way}"

/-- `verifyWeightBalance` of a certificate's JSON value. -/
def verifyWeightBalanceOfJson (j : Json) : Except String VerifiedWeightBalance := do
  let c ← fromJson? (α := WeightBalanceLit) j
  verifyWeightBalance c

/-- Parse a JSON string and `verifyWeightBalance` it. -/
def verifyWeightBalanceJson (s : String) : Except String VerifiedWeightBalance := do
  let j ← Json.parse s
  verifyWeightBalanceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceWeightBalance

open Englib.Run Englib.Cert

/-- Checks `weight-balance` certificates. -/
def checkWeightBalance : KindCheck := .json fun j => do
  let V ← verifyWeightBalanceOfJson j
  pure ("within-limits",
    s!"  ({V.n} items; ",
    ["weighing report of the aircraft", "limits from the flight manual"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "weight-balance", check := checkWeightBalance }]

end Englib.Cert.Kinds.AerospaceWeightBalance
