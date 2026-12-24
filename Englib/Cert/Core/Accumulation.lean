/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Accumulation.Defs

/-!
# Error accumulation certificates (JSON)

An `error-accumulation` certificate claims that an error carried from step to step, amplified by
at most `amplification` and increased by at most `perStep` at each step, from at most `initial`
at the start, stays within `bound`: at every step up to `steps`, or at every step for ever.

```json
{ "kind": "error-accumulation", "amplification": "9/10", "perStep": 1e-6, "bound": 1e-5 }
```

## Main definitions

* `Cert.ErrorAccumulationLit`, `Cert.VerifiedErrorAccumulation`,
  `Cert.verifyErrorAccumulationJson`.

## Main statements

In `Englib.Cert.Core.Accumulation.Meaning`:

* `Cert.VerifiedErrorAccumulation.le`: **every error sequence with these amplification, error
  per step and initial error stays within the bound.**

## Implementation notes

The amplification and the error per step are the evidence: the checker does not see the step.

## Tags

certificate, JSON, error propagation, accumulation, recurrence
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ErrorAccumulationLit where
  /-- Must be `"error-accumulation"`. -/
  kind : String
  /-- `L ≥ 0`: each step multiplies an earlier error by at most `L`. -/
  amplification : RatLit
  /-- `δ ≥ 0`: each step adds at most `δ` of its own error. -/
  perStep : RatLit
  /-- `e₀ ≥ 0`: the error at the start (default `0`). -/
  initial : Option RatLit := none
  /-- The number of steps the bound covers; without it, every step (then `L < 1`). -/
  steps : Option Nat := none
  /-- The claimed bound. -/
  bound : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `error-accumulation` certificate. -/
structure VerifiedErrorAccumulation where
  /-- The amplification `L`. -/
  L : Rat
  /-- The error per step `δ`. -/
  δ : Rat
  /-- The initial error `e₀`. -/
  e0 : Rat
  /-- The steps covered, if limited. -/
  steps : Option Nat
  /-- The claimed bound. -/
  bound : Rat
  /-- The checker's bound. -/
  err : Rat
  /-- **Proof**: the checker's bound, its conditions met. -/
  herr : Accumulation.accumUp L δ e0 steps = some err
  /-- **Proof**: it is at most the claimed bound. -/
  hle : err ≤ bound

/-- Validate a raw `error-accumulation` certificate. -/
def verifyErrorAccumulation (c : ErrorAccumulationLit) :
    Except String VerifiedErrorAccumulation := do
  unless c.kind = "error-accumulation" do
    throw s!"kind: expected \"error-accumulation\", got \"{c.kind}\""
  let e0l := c.initial.getD ⟨0, 1⟩
  checkVector "amplification, perStep, initial, bound" #[c.amplification, c.perStep, e0l,
    c.bound] 4
  let L := c.amplification.toRat
  let δ := c.perStep.toRat
  let e0 := e0l.toRat
  let bound := c.bound.toRat
  if L < 0 then throw "amplification: must not be negative"
  if δ < 0 then throw "perStep: must not be negative"
  if e0 < 0 then throw "initial: must not be negative"
  match h : Accumulation.accumUp L δ e0 c.steps with
  | none =>
    throw s!"amplification: {showShort L} ≥ 1, so the error may grow without bound; give \
      steps for a bound over a number of steps, or show a smaller amplification"
  | some err =>
    if hle : err ≤ bound then pure ⟨L, δ, e0, c.steps, bound, err, h, hle⟩
    else
      let over := match c.steps with
        | some k => s!"over {k} steps"
        | none => "at every step"
      throw s!"bound: the error may reach {showShort err} {over}, above the claimed \
        {showShort bound}"

/-- `verifyErrorAccumulation` of a certificate's JSON value. -/
def verifyErrorAccumulationOfJson (j : Json) : Except String VerifiedErrorAccumulation := do
  let c ← fromJson? (α := ErrorAccumulationLit) j
  verifyErrorAccumulation c

/-- Parse a JSON string and `verifyErrorAccumulation` it. -/
def verifyErrorAccumulationJson (s : String) : Except String VerifiedErrorAccumulation := do
  let j ← Json.parse s
  verifyErrorAccumulationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreAccumulation

open Englib.Run Englib.Cert

/-- Checks `error-accumulation` certificates. -/
def checkErrorAccumulation : KindCheck := .custom fun kind contents report => do
  match verifyErrorAccumulationJson contents with
  | .ok V =>
    let evidence := ["each step multiplies an earlier error by at most the amplification (a \
      Lipschitz constant of the step, in the norm of the errors)",
      "each step adds at most perStep of its own error (rounding, truncation, model)",
      "the error at the start is at most initial"]
    let over := match V.steps with
      | some k => s!"up to step {k}"
      | none => "at every step"
    report true [("kind", kind), ("verdict", "error-bounded"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (error at most {showShort V.bound} {over}; evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "error-accumulation", check := checkErrorAccumulation }]

end Englib.Cert.Kinds.CoreAccumulation
