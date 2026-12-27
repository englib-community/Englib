/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.Formula.Uncertainty.Defs

/-!
# Measurement uncertainty certificates (JSON)

A `measurement-uncertainty` certificate gives a measurement model `y = f(x₁, …, xₙ)` (a formula,
as for `robust`), each input with its `estimate`, its standard `uncertainty` and the range
`[lo, hi]` it cannot leave, and claims a combined standard `uncertainty` for the result:

```json
{ "kind": "measurement-uncertainty", "formula": {...},
  "inputs": [{"name": "length", "estimate": {...}, "uncertainty": {...},
              "lo": {...}, "hi": {...}}],
  "uncertainty": {...}, "independent": false }
```

With `"independent": false` (the default) the claim holds whatever the correlations between
inputs: `E[(f(X) − f(x̂))²] ≤ u_c²` (`Uncertainty.msq_le`). With `"independent": true` the inputs
are taken as pairwise independent, and the model must be linear on the box (every slope range a
single number): then `Var f(X) ≤ u_c²` with the GUM formula `Σ cᵢ² uᵢ²`
(`Uncertainty.variance_le_of_linear`).

## Main definitions

* `Cert.UncertaintyLit`, `Cert.VerifiedUncertainty`, `Cert.verifyUncertaintyJson`.

## Main statements

* `Cert.VerifiedUncertainty.msq_le`: **any correlation**.
* `Cert.VerifiedUncertainty.variance_le_of_linear`: **independent inputs, linear model**.

## Tags

certificate, JSON, measurement uncertainty, GUM
-/

@[expose] public section

open Englib.Run Englib.Formula

namespace Englib.Cert

/-- An input of a measurement model (raw). -/
structure UncInputLit where
  /-- Name (for messages). -/
  name : String := ""
  /-- The estimate `x̂ᵢ`. -/
  estimate : RatLit
  /-- The standard uncertainty `uᵢ`. -/
  uncertainty : RatLit
  /-- The lowest value the input can take. -/
  lo : RatLit
  /-- The highest value the input can take. -/
  hi : RatLit
  deriving ToJson, Repr, Inhabited

instance : FromJson UncInputLit where
  fromJson? j := do
    pure { name := ← getOpt j "name" "", estimate := ← j.getObjValAs? _ "estimate",
           uncertainty := ← j.getObjValAs? _ "uncertainty", lo := ← j.getObjValAs? _ "lo",
           hi := ← j.getObjValAs? _ "hi" }

/-- Raw (untrusted) measurement uncertainty certificate. -/
structure UncertaintyLit where
  /-- `"measurement-uncertainty"`. -/
  kind : String
  /-- The measurement model (JSON tree, as for `robust`). -/
  formula : Json
  /-- The inputs. -/
  inputs : Array UncInputLit
  /-- The combined standard uncertainty claimed. -/
  uncertainty : RatLit
  /-- Whether the inputs are pairwise independent (default `false`). -/
  independent : Bool := false
  deriving ToJson

instance : FromJson UncertaintyLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", formula := ← j.getObjValAs? _ "formula",
           inputs := ← j.getObjValAs? _ "inputs", uncertainty := ← j.getObjValAs? _ "uncertainty",
           independent := ← getOpt j "independent" false }

/-- The bound `Lᵢ` of the slopes of input `i`: the largest size in its slope range. -/
def uncL (box : Array (Interval Rat)) (f : Formula) (j : Nat) : Rat :=
  ((slopeQ box j f).map Uncertainty.absMaxQ).getD 0

/-- The sensitivity coefficient of input `i` when its slope range is a single number. -/
def uncC (box : Array (Interval Rat)) (f : Formula) (j : Nat) : Rat :=
  ((slopeQ box j f).map (·.lo)).getD 0

/-- The slope range of input `i` is a single number. -/
def uncPoint : Option (Interval Rat) → Bool
  | some S => decide (S.lo = S.hi)
  | none => false

/-- A verified measurement uncertainty certificate. -/
structure VerifiedUncertainty where
  /-- The ranges of the inputs. -/
  box : Array (Interval Rat)
  /-- The model. -/
  f : Formula
  /-- The estimates. -/
  est : Nat → Rat
  /-- The standard uncertainties. -/
  u : Nat → Rat
  /-- The combined standard uncertainty claimed. -/
  claim : Rat
  /-- **Proof**: the estimates lie in the box. -/
  hest : ∀ j (h : j < box.size), box[j].lo ≤ est j ∧ est j ≤ box[j].hi
  /-- **Proof**: every input has a slope range. -/
  hs : ∀ j < box.size, (slopeQ box j f).isSome
  /-- **Proof**: the model has a value at every point of the ranges
  (`VerifiedUncertainty.defined`), and names no input that is not listed. -/
  hdef : (encloseQ box f).isSome
  /-- **Proof**: every standard uncertainty is positive. -/
  hu : ∀ j < box.size, 0 < u j
  /-- The bound valid for any correlation, `Σ Lᵢ uᵢ`. -/
  rms : Rat
  /-- **Proof**: `Σ Lᵢ uᵢ ≤ rms`. -/
  hsum : (List.ofFn fun (j : Fin box.size) => (fun j : Nat => uncL box f j * u j) j).sum ≤ rms
  /-- Whether the inputs were declared independent (then the model is linear). -/
  independent : Bool
  /-- **Proof**: without independence, `rms ≤ u_c`. -/
  hclaim : independent = false → rms ≤ claim
  /-- **Proof**: when independent, every slope range is a single number and
  `Σ cᵢ² uᵢ² ≤ u_c²`. -/
  hlin : independent = true → (∀ j < box.size, uncPoint (slopeQ box j f) = true) ∧
    (List.ofFn fun (j : Fin box.size) =>
        (fun j : Nat => uncC box f j ^ 2 * u j ^ 2) j).sum ≤ claim ^ 2

/-- Validate a raw measurement uncertainty certificate. -/
def verifyUncertainty (c : UncertaintyLit) : Except String VerifiedUncertainty := do
  unless c.kind = "measurement-uncertainty" do
    throw s!"kind: expected \"measurement-uncertainty\", got \"{c.kind}\""
  let n := c.inputs.size
  if n = 0 then throw "inputs: none given"
  checkVector "uncertainty" #[c.uncertainty] 1
  let f ← parseFormula c.formula
  let name (j : Nat) : String :=
    let s := (c.inputs.getD j default).name
    if s = "" then s!"inputs[{j}]" else s!"input {j} ({s})"
  for inp in c.inputs, j in [0:n] do
    checkVector (name j) #[inp.estimate, inp.uncertainty, inp.lo, inp.hi] 4
    unless inp.lo.toRat ≤ inp.estimate.toRat ∧ inp.estimate.toRat ≤ inp.hi.toRat do
      throw s!"{name j}: the estimate {showShort inp.estimate.toRat} is outside its range \
        [{showShort inp.lo.toRat}, {showShort inp.hi.toRat}]"
    unless 0 < inp.uncertainty.toRat do
      throw s!"{name j}: the standard uncertainty must be positive (an input known exactly is \
        a constant of the formula)"
  let box : Array (Interval Rat) := c.inputs.map fun i => ⟨i.lo.toRat, i.hi.toRat⟩
  let est (j : Nat) : Rat := (c.inputs.getD j default).estimate.toRat
  let u (j : Nat) : Rat := (c.inputs.getD j default).uncertainty.toRat
  let claim := c.uncertainty.toRat
  for j in [0:n] do
    if (slopeQ box j f).isNone then
      throw s!"{name j}: the formula has no slope range over the input ranges (a divisor range \
        contains 0, a square root or a logarithm reaches 0, or a table is read outside its \
        points)"
  if (encloseQ box f).isNone then
    throw "formula: it has no value at some point of the input ranges (a logarithm of a negative \
      number), or it names an input that is not in the list"
  let total := (List.ofFn fun (j : Fin box.size) => (fun j : Nat => uncL box f j * u j) j).sum
  let shares := (List.range n).map fun j => (j, uncL box f j * u j)
  let top := shares.foldl (fun b x => if b.2 < x.2 then x else b) (0, 0)
  if c.independent then
    for j in [0:n] do
      unless uncPoint (slopeQ box j f) do
        let S := (slopeQ box j f).getD ⟨0, 0⟩
        throw s!"independent: the GUM formula is exact only for a model that is linear over the \
          input ranges, but the sensitivity to {name j} ranges from {showShort S.lo} to \
          {showShort S.hi}. Leave \"independent\" out to use the bound valid for any \
          correlation"
  let gum := (List.ofFn fun (j : Fin n) => (fun j : Nat => uncC box f j ^ 2 * u j ^ 2) j).sum
  unless decide (total ≤ claim) || (c.independent && decide (0 ≤ claim ∧ gum ≤ claim ^ 2)) do
    if c.independent then
      throw s!"uncertainty: Σ cᵢ² uᵢ² = {showShort gum} exceeds the square of the claimed \
        {showShort claim}"
    throw s!"uncertainty: the bound valid for any correlation is Σ Lᵢ uᵢ = {showShort total}, \
      above the {showShort claim} claimed; the largest term comes from {name top.1} \
      ({showShort top.2}). If the inputs are independent and the model is linear, set \
      \"independent\": true"
  -- Build the proofs.
  if hest : ∀ j (h : j < box.size), box[j].lo ≤ est j ∧ est j ≤ box[j].hi then
  if hs : ∀ j < box.size, (slopeQ box j f).isSome then
  if hd : (encloseQ box f).isSome then
  if hu : ∀ j < box.size, 0 < u j then
  if hlin : c.independent = true → (∀ j < box.size, uncPoint (slopeQ box j f) = true) ∧
      (List.ofFn fun (j : Fin box.size) =>
          (fun j : Nat => uncC box f j ^ 2 * u j ^ 2) j).sum ≤ claim ^ 2 then
  if hcl : c.independent = false → total ≤ claim then
    have htot : _ ≤ total := Rat.le_refl
    pure ⟨box, f, est, u, claim, hest, hs, hd, hu, total, htot, c.independent, hcl, hlin⟩
  else throw "uncertainty: the bound valid for any correlation is above the claim"
  else throw "independent: the check failed"
  else throw "inputs: a standard uncertainty is not positive"
  else throw "formula: it has no value at some point of the input ranges"
  else throw "formula: an input has no slope range"
  else throw "inputs: an estimate is outside its range"

/-- `verifyUncertainty` of a certificate's JSON value. -/
def verifyUncertaintyOfJson (j : Json) : Except String VerifiedUncertainty := do
  let c ← fromJson? (α := UncertaintyLit) j
  verifyUncertainty c

/-- Parse a JSON string and `verifyUncertainty` it. -/
def verifyUncertaintyJson (s : String) : Except String VerifiedUncertainty := do
  let j ← Json.parse s
  verifyUncertaintyOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreFormulaUncertainty

open Englib.Run Englib.Cert

/-- Checks `measurement-uncertainty` certificates. -/
def checkUncertainty : KindCheck := .json fun j => do
  let V ← verifyUncertaintyOfJson j
  let n := V.box.size
  let gum := (List.ofFn fun (j : Fin n) => (fun j : Nat => uncC V.box V.f j ^ 2 * V.u j ^ 2) j).sum
  let what := if V.independent then
      s!"independent inputs, linear model: variance at most {showShort V.claim}²" ++
        s!" (Σ cᵢ² uᵢ² = {showShort gum}); "
    else s!"any correlation: root mean square deviation at most {showShort V.rms}; "
  pure ("uncertainty-bounded", s!"  ({what}{n} inputs; ",
    ["the standard uncertainty of each input (calibration, repeated readings)",
      "the range each input cannot leave",
      if V.independent then "the independence of the inputs" else "nothing about correlations",
      "that the model describes the measurement"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "measurement-uncertainty", check := checkUncertainty,
    help :=
      "  kind = measurement-uncertainty: the uncertainty of a measurement result is at most\n" ++
      "                          the one claimed, from the uncertainties of its inputs\n" }]

end Englib.Cert.Kinds.CoreFormulaUncertainty
