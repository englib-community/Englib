/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.NiedererBenchmark.Defs
public import Englib.Core.Verification.GridConvergence.Defs

/-!
# N-version cardiac benchmark certificates (JSON)

A `niederer-benchmark` certificate reports a code's runs of the benchmark of Niederer et al.
(2011) (`Englib.Biomedical.NiedererBenchmark`): the set-up it used, in the units of Table 3, and
the activation time at `P8`, the corner opposite the stimulus, for some of the benchmark's space
and time steps. The checker accepts it when

* the set-up is the benchmark's, each value within the relative `setupTolerance`: slab, stimulus,
  `χ`, `C_m`, and the monodomain conductivities `σ_i σ_e / (σ_e + σ_i)`, which it computes
  itself; a refusal names the classic slips (an intracellular or extracellular conductivity
  instead of the monodomain one, `χ` or `C_m` per cm or per μm);
* every run uses one of the benchmark's space steps (`0.5`, `0.2`, `0.1` mm) and time steps
  (`0.05`, `0.01`, `0.005` ms), once, with a positive activation time;
* at the finest time step with runs at `0.2` and `0.1` mm, the grid convergence index of two
  meshes (refinement ratio `2`, factor of safety `3`, rule `"gci-v1"`;
  `Englib.Verification.GridConvergence`) is at most the claimed `uncertainty` of the activation
  time at `P8` on the finer mesh.

```json
{ "kind": "niederer-benchmark", "cellModel": "ten Tusscher and Panfilov 2006, epicardium",
  "setup": { "dimensions": [...], "stimulusEdge": {...}, "stimulusDuration": {...},
             "stimulusAmplitude": {...}, "chi": {...}, "capacitance": {...},
             "sigmaLong": {...}, "sigmaTrans": {...} },
  "setupTolerance": {...}, "runs": [ {"dx": {...}, "dt": {...}, "p8": {...}}, ... ],
  "formalOrder": 2, "uncertainty": {...} }
```

## Main definitions

* `Cert.NiedererLit`, `Cert.VerifiedNiederer`, `Cert.verifyNiedererJson`.

## Main statements

In `Meaning`: `Cert.VerifiedNiederer.setup_near` (**every set-up value is within the tolerance of
the benchmark's**) and `Cert.VerifiedNiederer.gci_le` (**the grid convergence index is at most
the claimed uncertainty**).

## Tags

certificate, JSON, cardiac electrophysiology, N-version benchmark, grid convergence index
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NiedererBenchmark

/-- The set-up used by the code, in the units of Table 3 of Niederer et al. (2011). -/
structure NiedererSetupLit where
  /-- Length, width and height of the slab (mm): `20`, `7`, `3`. -/
  dimensions : Array RatLit
  /-- Edge of the stimulated cube (mm). -/
  stimulusEdge : RatLit
  /-- Duration of the stimulus (ms). -/
  stimulusDuration : RatLit
  /-- Stimulus current (μA cm⁻³). -/
  stimulusAmplitude : RatLit
  /-- Surface-to-volume ratio `χ` (mm⁻¹). -/
  chi : RatLit
  /-- Membrane capacitance `C_m` (μF mm⁻²). -/
  capacitance : RatLit
  /-- Monodomain conductivity along the fibres (S m⁻¹). -/
  sigmaLong : RatLit
  /-- Monodomain conductivity across the fibres (S m⁻¹). -/
  sigmaTrans : RatLit
  deriving FromJson, ToJson, Repr

/-- One run: space step (mm), time step (ms), activation time at `P8` (ms). -/
structure NiedererRunLit where
  /-- Space step (mm). -/
  dx : RatLit
  /-- PDE time step (ms). -/
  dt : RatLit
  /-- Activation time at `P8` (ms), when the voltage first passes `0` mV. -/
  p8 : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `niederer-benchmark` certificate. -/
structure NiedererLit where
  /-- Must be `"niederer-benchmark"`. -/
  kind : String
  /-- The cell model used (reported; the benchmark's is ten Tusscher and Panfilov 2006,
  epicardium). -/
  cellModel : String
  /-- The set-up used. -/
  setup : NiedererSetupLit
  /-- Relative tolerance of every set-up value, at least `0`. -/
  setupTolerance : RatLit
  /-- The runs. -/
  runs : Array NiedererRunLit
  /-- Formal order of the method in space, at least `1`. -/
  formalOrder : Nat
  /-- Claimed uncertainty of the activation time at `P8` on the `0.1` mm mesh (ms). -/
  uncertainty : RatLit
  /-- The code (for the report). -/
  code : Option String := none
  deriving FromJson, ToJson, Repr

/-- Every set-up value is within `tol` of the benchmark's, in the order of `setup`. -/
def setupAll (tol : Rat) (vals : List Rat) : Bool :=
  vals.length == setup.length &&
    (vals.zip (setup.map (·.2))).all fun p => decide (Near tol p.1 p.2)

/-- Every run `(dx, dt, t₈)` uses a benchmark step in space and time, with `t₈ > 0`. -/
def runsAll (runs : List (Rat × Rat × Rat)) : Bool :=
  runs.all fun r => spacings.contains r.1 && timeSteps.contains r.2.1 && decide (0 < r.2.2)

open Englib.Verification.GridConvergence in
/-- The check: a nonnegative tolerance, the set-up, the runs, the two fine runs at the time step
`dtF` among them, and the grid convergence index of the two at most `U`. -/
def NiedererCheck (tol : Rat) (vals : List Rat) (runs : List (Rat × Rat × Rat)) (pf : Nat)
    (dtF f₁ f₂ U : Rat) : Prop :=
  0 ≤ tol ∧ setupAll tol vals = true ∧ runsAll runs = true ∧
    (fineSpacings.2, dtF, f₁) ∈ runs ∧ (fineSpacings.1, dtF, f₂) ∈ runs ∧
    TwoCheckQ (fineSpacings.1 / fineSpacings.2) pf f₁ f₂ U

instance (tol : Rat) (vals : List Rat) (runs : List (Rat × Rat × Rat)) (pf : Nat)
    (dtF f₁ f₂ U : Rat) : Decidable (NiedererCheck tol vals runs pf dtF f₁ f₂ U) := by
  unfold NiedererCheck; infer_instance

/-- A verified `niederer-benchmark` certificate. -/
structure VerifiedNiederer where
  /-- Relative tolerance of the set-up. -/
  tol : Rat
  /-- The set-up values, in the order of `NiedererBenchmark.setup`. -/
  vals : List Rat
  /-- The runs `(dx, dt, t₈)`. -/
  runs : List (Rat × Rat × Rat)
  /-- Formal order in space. -/
  pf : Nat
  /-- The finest time step with both fine runs. -/
  dtF : Rat
  /-- Activation time at `P8` on the `0.1` mm mesh. -/
  f₁ : Rat
  /-- Activation time at `P8` on the `0.2` mm mesh. -/
  f₂ : Rat
  /-- Claimed uncertainty. -/
  U : Rat
  /-- The cell model, as stated. -/
  cellModel : String
  /-- **Proof** of the check. -/
  ok : NiedererCheck tol vals runs pf dtF f₁ f₂ U

/-- A hint for a set-up value off the benchmark's: the classic slips. -/
def setupHint (tol : Rat) (name : String) (v : Rat) : String :=
  let near := fun e => decide (Near tol v e)
  match name with
  | "sigmaLong" =>
    if near sigmaIL then " (the intracellular conductivity: the monodomain one is \
      σ_i σ_e / (σ_e + σ_i))"
    else if near sigmaEL then " (the extracellular conductivity: the monodomain one is \
      σ_i σ_e / (σ_e + σ_i))"
    else ""
  | "sigmaTrans" =>
    if near sigmaIT then " (the intracellular conductivity: the monodomain one is \
      σ_i σ_e / (σ_e + σ_i))"
    else if near sigmaET then " (the extracellular conductivity: the monodomain one is \
      σ_i σ_e / (σ_e + σ_i))"
    else ""
  | "chi" =>
    if near (chi * 10) then " (per cm: the checker expects mm⁻¹)"
    else if near (chi / 1000) then " (per μm: the checker expects mm⁻¹)" else ""
  | "capacitance" =>
    if near (capacitance * 100) then " (per cm²: the checker expects μF mm⁻²)" else ""
  | _ => ""

/-- Validate a raw `niederer-benchmark` certificate. -/
def verifyNiederer (cert : NiedererLit) : Except String VerifiedNiederer := do
  unless cert.kind = "niederer-benchmark" do
    throw s!"kind: expected \"niederer-benchmark\", got \"{cert.kind}\""
  let s := cert.setup
  checkVector "setup.dimensions" s.dimensions 3
  let lits := s.dimensions.toList ++ [s.stimulusEdge, s.stimulusDuration, s.stimulusAmplitude,
    s.chi, s.capacitance, s.sigmaLong, s.sigmaTrans]
  checkVector "setup" lits.toArray setup.length
  checkVector "setupTolerance, uncertainty" #[cert.setupTolerance, cert.uncertainty] 2
  let tol := cert.setupTolerance.toRat
  unless decide (0 ≤ tol) do throw s!"setupTolerance: {showShort tol} is negative"
  let vals := lits.map (·.toRat)
  for (n, e) in setup, v in vals do
    unless decide (Near tol v e) do
      throw s!"setup.{n}: {showShort v} given, the benchmark's value is {showShort e} \
        (Niederer et al. 2011, Table 3){setupHint tol n v}"
  if cert.runs.isEmpty then throw "runs: no run"
  let mut runs : List (Rat × Rat × Rat) := []
  for r in cert.runs, i in [0:cert.runs.size] do
    checkVector s!"runs[{i}]" #[r.dx, r.dt, r.p8] 3
    let (dx, dt, t) := (r.dx.toRat, r.dt.toRat, r.p8.toRat)
    unless spacings.contains dx do
      throw s!"runs[{i}].dx: {showShort dx} mm is not a space step of the benchmark \
        (0.5, 0.2, 0.1 mm)"
    unless timeSteps.contains dt do
      throw s!"runs[{i}].dt: {showShort dt} ms is not a time step of the benchmark \
        (0.05, 0.01, 0.005 ms)"
    unless decide (0 < t) do throw s!"runs[{i}].p8: {showShort t} ms is not positive"
    if runs.any (fun q => q.1 == dx && q.2.1 == dt) then
      throw s!"runs[{i}]: a second run at dx = {showShort dx} mm, dt = {showShort dt} ms"
    runs := runs ++ [(dx, dt, t)]
  let at_ := fun (dx dt : Rat) => (runs.find? fun q => q.1 == dx && q.2.1 == dt).map (·.2.2)
  let fine := timeSteps.reverse.filterMap fun dt =>
    match at_ fineSpacings.2 dt, at_ fineSpacings.1 dt with
    | some f₁, some f₂ => some (dt, f₁, f₂)
    | _, _ => none
  let some (dtF, f₁, f₂) := fine.head? | throw "runs: no time step with runs at both 0.2 and \
    0.1 mm, which the grid convergence index needs"
  let U := cert.uncertainty.toRat
  let pf := cert.formalOrder
  if hok : NiedererCheck tol vals runs pf dtF f₁ f₂ U then
    pure ⟨tol, vals, runs, pf, dtF, f₁, f₂, U, cert.cellModel, hok⟩
  else
    if pf = 0 then throw "formalOrder: must be at least 1"
    unless decide (0 ≤ U) do throw s!"uncertainty: {showShort U} is negative"
    let gci := Verification.GridConvergence.fsOther * (f₂ - f₁).abs / (2 ^ pf - 1)
    throw s!"uncertainty: the grid convergence index of the activation time at P8 is \
      {showShort gci} ms (0.2 mm: {showShort f₂} ms, 0.1 mm: {showShort f₁} ms, dt = \
      {showShort dtF} ms, order {pf}, factor of safety 3), above the claimed {showShort U} ms"

/-- `verifyNiederer` of a certificate's JSON value. -/
def verifyNiedererOfJson (j : Json) : Except String VerifiedNiederer := do
  let cert ← fromJson? (α := NiedererLit) j
  verifyNiederer cert

/-- Parse a JSON string and `verifyNiederer` it. -/
def verifyNiedererJson (s : String) : Except String VerifiedNiederer := do
  let j ← Json.parse s
  verifyNiedererOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalNiedererBenchmark

open Englib.Run Englib.Cert Englib.NiedererBenchmark

/-- Checks `niederer-benchmark` certificates. -/
def checkNiederer : KindCheck := .json fun j => do
  let V ← verifyNiedererOfJson j
  let gci := Verification.GridConvergence.fsOther * (V.f₂ - V.f₁).abs / (2 ^ V.pf - 1)
  let fineTs := (V.runs.filter (·.1 == fineSpacings.2)).map (·.2.2)
  let spread := fineTs.foldl max (fineTs.headD 0) - fineTs.foldl min (fineTs.headD 0)
  pure ("converged",
    s!"  (set-up of Niederer et al. 2011 within {showShort V.tol}; {V.runs.length} runs; P8 \
      activated at {showShort V.f₁} ms on 0.1 mm, {showShort V.f₂} ms on 0.2 mm (dt = \
      {showShort V.dtF} ms): GCI {showShort gci} ≤ {showShort V.U} ms; spread over the time \
      steps on 0.1 mm {showShort spread} ms; cell model: {V.cellModel}; ",
    ["the runs are those of the code on the benchmark (the checker trusts the activation \
        times)",
      "the cell model, its initial state (Table 2), the stimulus placement and the fibre \
        direction are the code's: only their stated values are checked",
      "the GCI estimates the discretization error of one point; the benchmark has no exact \
        solution, so agreement with other codes is a separate comparison"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "niederer-benchmark", check := checkNiederer }]

end Englib.Cert.Kinds.BiomedicalNiedererBenchmark
