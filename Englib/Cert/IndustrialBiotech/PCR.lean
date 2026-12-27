/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.PCR.Defs

/-!
# PCR certificates (JSON)

A `pcr` certificate claims that a PCR run gives at least a target number of copies:
`N₀ (1 + e)ⁿ ≥ target` after `n` cycles at efficiency `e`.

```json
{ "kind": "pcr", "initial": {}, "efficiency": {}, "cycles": 0, "target": {} }
```

`efficiency` is a fraction (1 means each cycle doubles). Use the lowest efficiency measured on the
assay: the claim then holds for any higher efficiency.

## Main definitions

* `Cert.PcrLit`, `Cert.VerifiedPcr`, `Cert.verifyPcrJson`.

## Main statements

* `Cert.VerifiedPcr.reaches` (in `Englib.Cert.IndustrialBiotech.PCR.Meaning`): **the target is
  reached, also with more cycles or a higher
  efficiency**.

## Tags

certificate, JSON, PCR, amplification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PcrLit where
  /-- Must be `"pcr"`. -/
  kind : String
  /-- Copies at the start. -/
  initial : RatLit
  /-- Efficiency of a cycle (fraction). -/
  efficiency : RatLit
  /-- Number of cycles. -/
  cycles : Nat
  /-- Copies needed. -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified PCR certificate. -/
structure VerifiedPcr where
  /-- Copies at the start. -/
  N₀ : Rat
  /-- Efficiency. -/
  e : Rat
  /-- Cycles. -/
  n : Nat
  /-- Target. -/
  target : Rat
  /-- **Proof** of the check. -/
  ok : 0 ≤ N₀ ∧ 0 ≤ e ∧ target ≤ PCR.copiesQ N₀ e n
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("efficiency", e)]

/-- Validate a raw `pcr` certificate. -/
def verifyPcr (c : PcrLit) : Except String VerifiedPcr := do
  unless c.kind = "pcr" do throw s!"kind: expected \"pcr\", got \"{c.kind}\""
  checkVector "data" #[c.initial, c.efficiency, c.target] 3
  let N₀ := c.initial.toRat
  let e := c.efficiency.toRat
  let T := c.target.toRat
  let hs ← possible? [] [("efficiency", e)]
  if h : 0 ≤ N₀ ∧ 0 ≤ e ∧ T ≤ PCR.copiesQ N₀ e c.cycles then pure ⟨N₀, e, c.cycles, T, h, hs.down⟩
  else
    unless decide (0 ≤ N₀ ∧ 0 ≤ e) do throw "initial, efficiency: must not be negative"
    throw s!"after {c.cycles} cycles there are {showDec (PCR.copiesQ N₀ e c.cycles) 0} copies; {
      showDec T 0} are needed"

/-- `verifyPcr` of a certificate's JSON value. -/
def verifyPcrOfJson (j : Json) : Except String VerifiedPcr := do
  let c ← fromJson? (α := PcrLit) j
  verifyPcr c

/-- Parse a JSON string and `verifyPcr` it. -/
def verifyPcrJson (s : String) : Except String VerifiedPcr := do
  let j ← Json.parse s
  verifyPcrOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechPCR

open Englib.Run Englib.Cert

/-- Checks `pcr` certificates. -/
def checkPcr : KindCheck := .json fun j => do
  let V ← verifyPcrOfJson j
  pure ("target-reached",
    s!"  ({V.n} cycles; ",
    ["efficiency measured on the assay"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pcr", check := checkPcr }]

end Englib.Cert.Kinds.IndustrialBiotechPCR
