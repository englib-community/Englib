/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Fluid.Turbulent

/-!
# Pipe loss certificates (JSON)

A `pipe-loss` certificate claims that the head loss of a full round pipe is at most `allowed`.
**Outside the tests of the friction factor it is refused.**

```json
{ "kind": "pipe-loss", "friction": {}, "length": {}, "diameter": {}, "roughness": {},
  "speed": {}, "viscosity": {}, "gravity": {}, "allowed": {},
  "tests": [[{"name": "reynolds", "value": {}}, {"name": "roughness", "value": {}}]],
  "conditions": [] }
```

## Main definitions

* `Cert.PipeLossLit`, `Cert.VerifiedPipeLoss`, `Cert.verifyPipeLossJson`.

## Main statements

* `Cert.VerifiedPipeLoss.loss_le`: the loss is allowed, given the evidence on the friction factor.

## Implementation notes

The parameters `reynolds` and `roughness` (relative) of the tests are compared with the values
computed from the data.

## Tags

certificate, pipe, turbulent flow, range of validity, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Fluid

/-- Raw (untrusted) pipe loss certificate. -/
structure PipeLossLit where
  /-- Must be `"pipe-loss"`. -/
  kind : String
  /-- Upper bound of the friction factor. -/
  friction : RatLit
  /-- Length. -/
  length : RatLit
  /-- Diameter. -/
  diameter : RatLit
  /-- Size of the bumps of the wall. -/
  roughness : RatLit
  /-- Mean speed. -/
  speed : RatLit
  /-- Kinematic viscosity. -/
  viscosity : RatLit
  /-- Gravity. -/
  gravity : RatLit
  /-- Largest allowed head loss. -/
  allowed : RatLit
  /-- Parameters of each test. -/
  tests : Array (Array ParameterLit)
  /-- Other conditions of use. -/
  conditions : Array ParameterLit
  deriving FromJson, ToJson, Repr

/-- A verified pipe loss certificate. -/
structure VerifiedPipeLoss where
  /-- The pipe. -/
  pipe : TurbulentPipe
  /-- The tests. -/
  tests : List Validity.Point
  /-- Other conditions of use. -/
  others : Validity.Point
  /-- **Proof** of the check, range included. -/
  ok : pipe.Check tests others

/-- **The loss is allowed**, if evidence shows that the friction factor `f` respects the bound in
range. -/
theorem VerifiedPipeLoss.loss_le (V : VerifiedPipeLoss) {f : ℚ} (hf0 : 0 ≤ f)
    (hf : Validity.InHull V.tests (V.pipe.use V.others) → f ≤ V.pipe.friction) :
    headLoss f V.pipe.length V.pipe.diameter V.pipe.speed V.pipe.gravity ≤ V.pipe.allowed :=
  TurbulentPipe.loss_le V.ok hf0 hf

/-- The head loss as a function of friction factor, length, diameter and speed, and those
inputs by name, for advice (`adviseOk`, `adviseFail`). A change may leave the range of the
tests: the checker then refuses it. -/
def pipeLossModel (p : TurbulentPipe) : (Array ℚ → ℚ) × Array (String × ℚ) :=
  (fun xs => headLoss (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) p.gravity,
    #[("friction factor", p.friction), ("length", p.length), ("diameter", p.diameter),
      ("speed", p.speed)])

/-- Validate a raw pipe loss certificate. -/
def verifyPipeLoss (c : PipeLossLit) : Except String VerifiedPipeLoss := do
  unless c.kind = "pipe-loss" do throw s!"kind: expected \"pipe-loss\", got \"{c.kind}\""
  checkVector "data" #[c.friction, c.length, c.diameter, c.roughness, c.speed, c.viscosity,
    c.gravity, c.allowed] 8
  let p : TurbulentPipe := ⟨c.friction.toRat, c.length.toRat, c.diameter.toRat,
    c.roughness.toRat, c.speed.toRat, c.viscosity.toRat, c.gravity.toRat, c.allowed.toRat⟩
  if hs : p.Sound then
    let tests ← parseTests c.tests
    let others := (← parseConditions (p.use []) c.conditions).drop 2
    for x in p.use others do
      unless decide (Validity.Between tests x.1 x.2) do
        throw (outOfRange tests x.1 x.2)
    if hr : Validity.InHull tests (p.use others) then
      if hl : headLoss p.friction p.length p.diameter p.speed p.gravity ≤ p.allowed then
        pure ⟨p, tests, others, hr, hs, hl⟩
      else
        let v := headLoss p.friction p.length p.diameter p.speed p.gravity
        throw s!"the head loss {showShort v} is above the allowed one {showShort p.allowed}\
          {beyondText v p.allowed}.\
          {(fun (f, xs) => adviseFail f xs p.allowed true) (pipeLossModel p)}"
    else throw "out of range: a parameter of the tests is missing"
  else throw "data: a value has the wrong sign"

/-- Parse a JSON string and `verifyPipeLoss` it. -/
def verifyPipeLossJson (s : String) : Except String VerifiedPipeLoss := do
  let j ← Json.parse s
  let c ← fromJson? (α := PipeLossLit) j
  verifyPipeLoss c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalFluidTurbulent

open Englib.Run Englib.Cert

/-- Checks `pipe-loss` certificates. -/
def checkPipeLoss : KindCheck := .custom fun kind contents report => do
  match verifyPipeLossJson contents with
  | .ok V =>
    let evidence := ["in range, the friction factor is at most the stated one",
      "steady flow in a full round pipe; bends and valves are counted elsewhere"]
    report true [("kind", kind), ("verdict", "loss-allowed"),
      ("tests", V.tests.length), ("evidenceNeeded", toJson evidence)]
      (s!"  (in the range of {V.tests.length} tests; \
        {(fun (f, xs) => adviseOk f xs V.pipe.allowed true "head loss")
          (pipeLossModel V.pipe)}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pipe-loss", check := checkPipeLoss }]

end Englib.Cert.Kinds.FluidThermalFluidTurbulent
