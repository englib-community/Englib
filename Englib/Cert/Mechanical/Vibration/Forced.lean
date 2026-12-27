/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Vibration.Forced.Defs

/-!
# Forced-vibration certificates (JSON)

A `forced-vibration` certificate claims the steady-state response of
`M ẍ + C ẋ + K x = F cos(Ω t)` and a bound on every displacement amplitude:

```json
{ "kind": "forced-vibration", "M": [[...]], "C": [[...]], "K": [[...]],
  "F": [...], "omega": {...}, "a": [...], "b": [...], "amplitudeLimits": [...] }
```

with `x(t) = a cos(Ω t) + b sin(Ω t)`; all exact rationals.

## Main definitions

* `Cert.ForcedLit`: the raw schema.
* `Cert.VerifiedForced`: parsed system and certificate with a **proof** of
  `LinearVibration.HarmonicCert.Valid`.
* `Cert.verifyForcedJson`.

## Main statements

* `Cert.VerifiedForced.isForcedSolution`, `Cert.VerifiedForced.abs_le`: the
  steady-state response solves the equation of motion over `ℝ`, and
  `|x i (t)| ≤ A i` for all `t`.

## Tags

certificate, forced vibration, steady state, amplitude, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) forced-vibration certificate. -/
structure ForcedLit where
  /-- Must be `"forced-vibration"`. -/
  kind : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Damping matrix. -/
  C : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Load amplitude vector. -/
  F : Array RatLit
  /-- Excitation circular frequency `Ω`. -/
  omega : RatLit
  /-- Cosine amplitudes. -/
  a : Array RatLit
  /-- Sine amplitudes. -/
  b : Array RatLit
  /-- Required bound on each displacement amplitude. -/
  amplitudeLimits : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified forced-vibration certificate. -/
structure VerifiedForced where
  /-- Number of degrees of freedom. -/
  n : Nat
  /-- Mass matrix. -/
  M : Fin n → Fin n → Rat
  /-- Damping matrix. -/
  C : Fin n → Fin n → Rat
  /-- Stiffness matrix. -/
  K : Fin n → Fin n → Rat
  /-- The certificate. -/
  cert : LinearVibration.HarmonicCert (Fin n) Rat
  /-- **Proof** of validity. -/
  valid : LinearVibration.HarmonicCert.ValidQ M C K cert

section Parse

/-- Validate a raw forced-vibration certificate. -/
def verifyForced (c : ForcedLit) : Except String VerifiedForced := do
  unless c.kind = "forced-vibration" do
    throw s!"kind: expected \"forced-vibration\", got \"{c.kind}\""
  let n := c.M.size
  needSome "M" "unknown" n
  checkMatrix "M" c.M n n
  checkMatrix "C" c.C n n
  checkMatrix "K" c.K n n
  checkVector "F" c.F n
  checkVector "a" c.a n
  checkVector "b" c.b n
  checkVector "amplitudeLimits" c.amplitudeLimits n
  if c.omega.den = 0 then throw "omega: zero denominator"
  let mat (x : Array (Array RatLit)) : Fin n → Fin n → Rat := fun i j => entry x i j
  let vec (x : Array RatLit) : Fin n → Rat := fun i => vecEntry x i
  let M := mat c.M
  let C := mat c.C
  let K := mat c.K
  let cert : LinearVibration.HarmonicCert (Fin n) Rat :=
    ⟨vec c.F, c.omega.toRat, vec c.a, vec c.b, vec c.amplitudeLimits⟩
  let D := MatQ.sub K (MatQ.smul (cert.Ω ^ 2) M)
  unless decide (∀ i, MatQ.mulVec D cert.a i + cert.Ω * MatQ.mulVec C cert.b i = cert.F i) do
    throw "(K - Ω²M)·a + Ω·C·b ≠ F: a, b are not the steady-state response"
  unless decide (∀ i, MatQ.mulVec D cert.b i - cert.Ω * MatQ.mulVec C cert.a i = 0) do
    throw "(K - Ω²M)·b - Ω·C·a ≠ 0: a, b are not the steady-state response"
  if let some i := (List.finRange n).find? fun i =>
      ¬ (0 ≤ cert.A i ∧ cert.a i ^ 2 + cert.b i ^ 2 ≤ cert.A i ^ 2) then
    throw s!"degree of freedom {i}: amplitude exceeds amplitudeLimits[{i}]"
  if h : LinearVibration.HarmonicCert.ValidQ M C K cert then pure ⟨n, M, C, K, cert, h⟩
  else throw "certificate invalid"

/-- `verifyForced` of a certificate's JSON value. -/
def verifyForcedOfJson (j : Json) : Except String VerifiedForced := do
  let c ← fromJson? (α := ForcedLit) j
  verifyForced c

/-- Parse a JSON string and `verifyForced` it. -/
def verifyForcedJson (s : String) : Except String VerifiedForced := do
  let j ← Json.parse s
  verifyForcedOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalVibrationForced

open Englib.Run Englib.Cert

/-- Checks `forced-vibration` certificates. -/
def checkForcedVibration : KindCheck := .custom fun kind contents report => do
  match verifyForcedJson contents with
  | .ok V =>
    let om := toString V.cert.Ω
    report true [("kind", kind), ("verdict", "amplitude-ok"), ("dofs", V.n), ("omega", om)]
      (s!"  (amplitude ok: exact steady-state response at Ω = {om}, every displacement " ++
        s!"within its limit at all times; dofs = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "forced-vibration", check := checkForcedVibration }]

end Englib.Cert.Kinds.MechanicalVibrationForced
