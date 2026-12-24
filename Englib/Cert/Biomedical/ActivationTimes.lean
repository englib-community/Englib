/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.ActionPotential.Defs

/-!
# Activation time, action potential duration and conduction velocity certificates (JSON)

An `activation-times` certificate gives voltage traces sampled by a cardiac simulation (or an
experiment) at some points, with the activation time claimed at each, optionally an action
potential duration `APD_x`, and conduction velocities between pairs of points. The checker
computes each quantity itself from the samples (`Englib.Biomedical.ActionPotential`: the first
crossing of the threshold from below, the trace interpolated linearly between samples; the
repolarization from above after the peak) and checks that the claimed value is within
`tolerance`. A velocity is checked against the distance between the two points and the
difference of their computed activation times, exactly, with squares.

```json
{ "kind": "activation-times", "threshold": 0,
  "tolerance": 0.01,
  "traces": [ { "name": "P1", "position": [...], "t": [...], "V": [...],
                "activation": {...}, "apd": {"fraction": 0.9, "value": {...}} } ],
  "velocities": [ { "from": "P1", "to": "P8", "value": {...}, "tolerance": {...} } ] }
```

Units are the certificate's (for example ms, mV and mm, so velocities in mm/ms = m/s).

## Main definitions

* `Cert.ActivationLit`, `Cert.VerifiedActivation`, `Cert.verifyActivationJson`.

## Main statements

In `Englib.Cert.Biomedical.ActivationTimes.Meaning`: each claimed activation time and APD is
within the tolerance of the first crossing of the interpolated trace, and each velocity within
its tolerance of the distance over the difference of activation times.

## Tags

certificate, JSON, cardiac electrophysiology, activation time, APD, conduction velocity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.ActionPotential

/-- A trace, read. -/
structure TraceQ where
  /-- Its name. -/
  name : String
  /-- The position of its point (possibly empty when no velocity uses it). -/
  pos : List Rat
  /-- The samples `(t, V)`. -/
  samples : List Sample
  /-- The claimed activation time. -/
  act : Rat
  /-- The claimed `APD_x`, with `x`, if any. -/
  apd : Option (Rat × Rat)

/-- The activation time computed from a trace (`0` if there is none). -/
def actOf (θ : Rat) (tr : TraceQ) : Rat := (activation θ tr.samples).getD 0

/-- A trace passes: increasing times, a crossing, the claimed activation time and APD within the
tolerance of the computed ones. -/
def TraceOk (θ tol : Rat) (tr : TraceQ) : Prop :=
  Increasing tr.samples ∧ (activation θ tr.samples).isSome = true ∧
    (actOf θ tr - tr.act).abs ≤ tol ∧
    ∀ xc ∈ tr.apd.toList, (apd θ xc.1 tr.samples).isSome = true ∧
      ((apd θ xc.1 tr.samples).getD 0 - xc.2).abs ≤ tol

instance (θ tol : Rat) (tr : TraceQ) : Decidable (TraceOk θ tol tr) := by
  unfold TraceOk; infer_instance

/-- A velocity, read: from trace `i` to trace `j`, claimed value and tolerance. -/
structure VelQ where
  /-- Index of the first trace. -/
  i : Nat
  /-- Index of the second trace. -/
  j : Nat
  /-- Claimed velocity. -/
  c : Rat
  /-- Tolerance. -/
  tol : Rat

/-- An empty trace, for indices out of range. -/
def TraceQ.empty : TraceQ := ⟨"", [], [], 0, none⟩

/-- A velocity passes: `|c − d / Δt| ≤ tol` with the distance between the two points and the
difference of their computed activation times, decided with squares. -/
def VelOk (θ : Rat) (trs : List TraceQ) (v : VelQ) : Prop :=
  VelocityOk (dist2 (trs.getD v.i TraceQ.empty).pos (trs.getD v.j TraceQ.empty).pos)
    (actOf θ (trs.getD v.j TraceQ.empty) - actOf θ (trs.getD v.i TraceQ.empty)) v.c v.tol

instance (θ : Rat) (trs : List TraceQ) (v : VelQ) : Decidable (VelOk θ trs v) := by
  unfold VelOk; infer_instance

/-- `APD_x` claimed in JSON. -/
structure ApdLit where
  /-- The fraction `x` of repolarization (`9/10` for APD90). -/
  fraction : RatLit
  /-- The claimed duration. -/
  value : RatLit
  deriving FromJson, ToJson, Repr

/-- A trace in JSON. -/
structure TraceLit where
  /-- Its name. -/
  name : String
  /-- The position of its point. -/
  position : Option (Array RatLit) := none
  /-- Times of the samples, increasing. -/
  t : Array RatLit
  /-- Voltages of the samples. -/
  V : Array RatLit
  /-- Claimed activation time. -/
  activation : RatLit
  /-- Claimed action potential duration. -/
  apd : Option ApdLit := none
  deriving FromJson, ToJson, Repr

/-- A velocity in JSON. -/
structure VelocityLit where
  /-- Name of the first trace. -/
  «from» : String
  /-- Name of the second trace. -/
  to : String
  /-- Claimed velocity. -/
  value : RatLit
  /-- Tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `activation-times` certificate. -/
structure ActivationLit where
  /-- Must be `"activation-times"`. -/
  kind : String
  /-- Activation threshold (0 mV in Niederer et al. 2011). -/
  threshold : RatLit
  /-- Largest accepted difference for activation times and durations. -/
  tolerance : RatLit
  /-- The traces. -/
  traces : Array TraceLit
  /-- Conduction velocities. -/
  velocities : Option (Array VelocityLit) := none
  /-- Where the traces come from (for the report). -/
  source : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `activation-times` certificate. -/
structure VerifiedActivation where
  /-- Threshold. -/
  θ : Rat
  /-- Tolerance. -/
  tol : Rat
  /-- The traces. -/
  traces : List TraceQ
  /-- The velocities. -/
  vels : List VelQ
  /-- **Proof** that every trace passes. -/
  ok : ∀ tr ∈ traces, TraceOk θ tol tr
  /-- **Proof** that every velocity passes. -/
  okVel : ∀ v ∈ vels, VelOk θ traces v

/-- A rational as a float, for messages. -/
def ratFloat (q : Rat) : Float := Float.ofInt (q * 2 ^ 64).floor / Float.ofNat (2 ^ 64)

/-- Validate a raw `activation-times` certificate. -/
def verifyActivation (cert : ActivationLit) : Except String VerifiedActivation := do
  unless cert.kind = "activation-times" do
    throw s!"kind: expected \"activation-times\", got \"{cert.kind}\""
  checkVector "threshold, tolerance" #[cert.threshold, cert.tolerance] 2
  let θ := cert.threshold.toRat
  let tol := cert.tolerance.toRat
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  if cert.traces.isEmpty then throw "traces: none given"
  let mut trs : List TraceQ := []
  for tr in cert.traces do
    let n := tr.t.size
    unless 2 ≤ n do throw s!"{tr.name}: at least two samples needed"
    unless tr.V.size = n do throw s!"{tr.name}: {n} times but {tr.V.size} voltages"
    checkVector s!"{tr.name}.t" tr.t n
    checkVector s!"{tr.name}.V" tr.V n
    checkVector s!"{tr.name}.activation" #[tr.activation] 1
    let pos := (tr.position.getD #[]).toList.map RatLit.toRat
    if let some p := tr.position then checkVector s!"{tr.name}.position" p p.size
    let samples := (tr.t.toList.map RatLit.toRat).zip (tr.V.toList.map RatLit.toRat)
    unless decide (Increasing samples) do throw s!"{tr.name}: the times must increase"
    let apd? ← match tr.apd with
      | none => pure none
      | some a => do
        checkVector s!"{tr.name}.apd" #[a.fraction, a.value] 2
        unless decide (0 < a.fraction.toRat ∧ a.fraction.toRat < 1) do
          throw s!"{tr.name}.apd.fraction: must be between 0 and 1"
        pure (some (a.fraction.toRat, a.value.toRat))
    if trs.any (·.name == tr.name) then throw s!"{tr.name}: two traces have this name"
    trs := trs ++ [⟨tr.name, pos, samples, tr.activation.toRat, apd?⟩]
  for tr in trs do
    unless decide (TraceOk θ tol tr) do
      match activation θ tr.samples with
      | none =>
        if decide (θ ≤ (tr.samples.headD (0, 0)).2) then
          throw s!"{tr.name}: the first sample is already at or above the threshold \
            {showShort θ}: no activation from rest"
        else throw s!"{tr.name}: the trace never reaches the threshold {showShort θ}"
      | some a =>
        unless decide ((a - tr.act).abs ≤ tol) do
          throw s!"{tr.name}: activation time {showShort a} from the trace, {showShort tr.act} \
            claimed (tolerance {showShort tol})"
        match tr.apd with
        | none => throw s!"{tr.name}: internal"
        | some (x, c) =>
          match ActionPotential.apd θ x tr.samples with
          | none => throw s!"{tr.name}: the trace does not repolarize to {showShort x} of its \
              amplitude after its peak"
          | some d => throw s!"{tr.name}: APD at {showShort x} is {showShort d} from the trace, \
              {showShort c} claimed (tolerance {showShort tol})"
  let mut vels : List VelQ := []
  for v in cert.velocities.getD #[] do
    checkVector s!"velocity {v.from}-{v.to}" #[v.value, v.tolerance] 2
    let some i := trs.findIdx? (·.name == v.from)
      | throw s!"velocity: no trace named {v.from}"
    let some j := trs.findIdx? (·.name == v.to)
      | throw s!"velocity: no trace named {v.to}"
    let a := trs.getD i TraceQ.empty
    let b := trs.getD j TraceQ.empty
    unless a.pos.length = b.pos.length ∧ 0 < a.pos.length do
      throw s!"velocity {v.from}-{v.to}: both traces need positions of the same dimension"
    let w : VelQ := ⟨i, j, v.value.toRat, v.tolerance.toRat⟩
    unless decide (VelOk θ trs w) do
      let dt := actOf θ b - actOf θ a
      unless decide (0 < dt) do
        throw s!"velocity {v.from}-{v.to}: {v.to} activates at {showShort (actOf θ b)}, not \
          after {v.from} ({showShort (actOf θ a)})"
      let d := Float.sqrt (ratFloat (dist2 a.pos b.pos))
      throw s!"velocity {v.from}-{v.to}: about {d / ratFloat dt} from the positions and the \
        activation times, {showShort w.c} claimed (tolerance {showShort w.tol})"
    vels := vels ++ [w]
  if h1 : ∀ tr ∈ trs, TraceOk θ tol tr then
    if h2 : ∀ v ∈ vels, VelOk θ trs v then
      pure ⟨θ, tol, trs, vels, h1, h2⟩
    else throw "internal: velocities"
  else throw "internal: traces"

/-- `verifyActivation` of a certificate's JSON value. -/
def verifyActivationOfJson (j : Json) : Except String VerifiedActivation := do
  let cert ← fromJson? (α := ActivationLit) j
  verifyActivation cert

/-- Parse a JSON string and `verifyActivation` it. -/
def verifyActivationJson (s : String) : Except String VerifiedActivation := do
  let j ← Json.parse s
  verifyActivationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalActivationTimes

open Englib.Run Englib.Cert

/-- Checks `activation-times` certificates. -/
def checkActivation : KindCheck := .json fun j => do
  let V ← verifyActivationOfJson j
  let acts := ", ".intercalate (V.traces.map fun tr => s!"{tr.name} {showShort (actOf V.θ tr)}")
  pure ("quantities-checked",
    s!"  ({V.traces.length} traces, {V.vels.length} velocities; activation at \
      {showShort V.θ}: {acts}; ",
    ["the traces are those of the simulation or the experiment (the checker trusts them)",
      "linear interpolation between samples: the sampling interval limits the accuracy",
      "the conventions of activation and APD are those stated in \
        Englib.Biomedical.ActionPotential"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "activation-times", check := checkActivation }]

end Englib.Cert.Kinds.BiomedicalActivationTimes
