/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.Recovery.Defs

/-!
# Downstream recovery certificates (JSON)

A `downstream-recovery` certificate claims that a train of purification steps (centrifuge,
filtration, chromatography, drying) keeps at least a given share of the product
(`Englib.IndustrialBiotech.Recovery`): the overall yield is the product `∏ yᵢ` of the step yields:

```json
{ "kind": "downstream-recovery", "yields": [{...}, ...], "minOverall": {...} }
```

Units: fractions.

## Main definitions

* `Cert.RecoveryLit`, `Cert.VerifiedRecovery`, `Cert.verifyRecoveryJson`.

## Main statements

* `Cert.VerifiedRecovery.overall_ge` (in `Englib.Cert.IndustrialBiotech.Recovery.Meaning`): **the
  overall yield is at least the claim**, and any
  single step keeps at least as much.

## Tags

certificate, JSON, downstream processing, recovery, yield
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RecoveryLit where
  /-- Must be `"downstream-recovery"`. -/
  kind : String
  /-- Yields of the steps. -/
  yields : Array RatLit
  /-- Smallest overall yield claimed. -/
  minOverall : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: every yield between 0 and 1, and the overall yield at least the claim. -/
def RecoveryCheck {n : Nat} (y : Fin n → Rat) (Y : Rat) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Y ≤ Recovery.overallQ y

instance {n : Nat} (y : Fin n → Rat) (Y : Rat) : Decidable (RecoveryCheck y Y) := by
  unfold RecoveryCheck; infer_instance

/-- A verified `downstream-recovery` certificate. -/
structure VerifiedRecovery where
  /-- Number of steps. -/
  n : Nat
  /-- Yields of the steps. -/
  y : Fin n → Rat
  /-- Overall yield claimed. -/
  Y : Rat
  /-- **Proof** of the check. -/
  ok : RecoveryCheck y Y

/-- Validate a raw `downstream-recovery` certificate. -/
def verifyRecovery (c : RecoveryLit) : Except String VerifiedRecovery := do
  unless c.kind = "downstream-recovery" do
    throw s!"kind: expected \"downstream-recovery\", got \"{c.kind}\""
  let n := c.yields.size
  if n = 0 then throw "yields: no step given"
  checkVector "yields" c.yields n
  checkVector "minOverall" #[c.minOverall] 1
  let y : Fin n → Rat := fun i => vecEntry c.yields i
  let Y := c.minOverall.toRat
  if h : RecoveryCheck y Y then pure ⟨n, y, Y, h⟩
  else
    unless decide (∀ i, 0 ≤ y i ∧ y i ≤ 1) do throw "yields: every yield must be between 0 and 1"
    let got := Recovery.overallQ y
    let ys := c.yields.toList.map RatLit.toRat
    let worst := (List.range ys.length).foldl
      (fun j i => if ys.getD i 0 < ys.getD j 0 then i else j) 0
    throw s!"recovery: the {n} steps keep {showShort (got * 100)}% of the product, less than \
      the {showShort (Y * 100)}% claimed. The weakest step is step {worst + 1} \
      ({showShort (ys.getD worst 0 * 100)}%)"

/-- `verifyRecovery` of a certificate's JSON value. -/
def verifyRecoveryOfJson (j : Json) : Except String VerifiedRecovery := do
  let c ← fromJson? (α := RecoveryLit) j
  verifyRecovery c

/-- Parse a JSON string and `verifyRecovery` it. -/
def verifyRecoveryJson (s : String) : Except String VerifiedRecovery := do
  let j ← Json.parse s
  verifyRecoveryOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechRecovery

open Englib.Run Englib.Cert

/-- Checks `downstream-recovery` certificates. -/
def checkRecovery : KindCheck := .json fun j => do
  let V ← verifyRecoveryOfJson j
  pure ("recovery-ok",
    s!"  ({showShort (Recovery.overallQ V.y * 100)}% over {V.n} steps; ",
    ["each step's yield measured on its own; steps independent",
      "product quality (purity, activity) is another check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "downstream-recovery", check := checkRecovery }]

end Englib.Cert.Kinds.IndustrialBiotechRecovery
