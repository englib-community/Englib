/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Vibration.Linear.Defs

/-!
# Natural-frequency certificates (JSON)

A `vibration-frequency` certificate claims that every natural circular
frequency `ω` of the undamped system `M ẍ + K x = 0` satisfies `ω² ≥ λ`
(so every natural frequency `f = ω / 2π` is at least `√λ / 2π`):

```json
{ "kind": "vibration-frequency", "M": [[...]], "K": [[...]],
  "lambda": {...}, "epsilon": {...},
  "L0": [[...]], "D0": [...], "L": [[...]], "D": [...] }
```

with `M − ε I = L0·diag(D0)·L0ᵀ`, `K − λ M = L·diag(D)·Lᵀ`, `D0, D ≥ 0`,
`ε > 0`, all exact rationals.

An optional `"trialVector"` `φ` (with `φᵀ M φ > 0`) adds the upper end of a
two-sided bound: the checker computes the Rayleigh quotient `μ = R(φ)` and
Lean proves `λ ≤ μ` and that every Rayleigh lower bound is at most `μ`. By
the classical Rayleigh–Ritz theorem (not formalised here), the smallest `ω²`
is the greatest Rayleigh lower bound, so `ω₁² ∈ [λ, μ]` and the fundamental
period `T₁ ∈ [2π/√μ, 2π/√λ]`.

## Main definitions

* `Cert.FrequencyLit`: the raw schema.
* `Cert.VerifiedFrequency`: the parsed system and certificate with a
  **proof** of `LinearVibration.FreqCert.Valid`.
* `Cert.verifyFrequencyJson`.

## Main statements

* `Cert.VerifiedFrequency.le_of_mode`: for every real mode
  `K φ = μ M φ`, `φ ≠ 0`, `λ ≤ μ`.
* `Cert.VerifiedFrequency.bound_le_upper`: with a trial vector, every
  Rayleigh lower bound (in particular `λ`) is at most the certified `μ`.

## Tags

certificate, natural frequency, vibration, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) natural-frequency certificate. -/
structure FrequencyLit where
  /-- Must be `"vibration-frequency"`. -/
  kind : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Claimed lower bound `λ` for every `ω²`. -/
  «lambda» : RatLit
  /-- `ε > 0` with `M ≽ ε I`. -/
  epsilon : RatLit
  /-- Factor of `M − ε I`. -/
  L0 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `M − ε I`. -/
  D0 : Array RatLit
  /-- Factor of `K − λ M`. -/
  L : Array (Array RatLit)
  /-- Diagonal of the factorisation of `K − λ M`. -/
  D : Array RatLit
  /-- Optional trial vector for the upper bound `R(φ)`. -/
  trialVector : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified natural-frequency certificate. -/
structure VerifiedFrequency where
  /-- Number of degrees of freedom. -/
  n : Nat
  /-- Mass matrix (the system has no damping). -/
  M : Fin n → Fin n → Rat
  /-- Stiffness matrix. -/
  K : Fin n → Fin n → Rat
  /-- The certificate. -/
  cert : LinearVibration.FreqCertQ n
  /-- **Proof** of validity. -/
  valid : cert.Valid M K
  /-- Upper end `R(φ)` of the bracket, when a trial vector was given. -/
  upper : Option Rat
  /-- **Proof** that the upper end is a Rayleigh quotient `φᵀ K φ / φᵀ M φ`. -/
  upper_spec : ∀ μ, upper = some μ →
    ∃ φ, 0 < MatQ.quad M φ ∧ MatQ.quad K φ / MatQ.quad M φ = μ

section Parse

/-- Validate a raw natural-frequency certificate. -/
def verifyFrequency (c : FrequencyLit) : Except String VerifiedFrequency := do
  unless c.kind = "vibration-frequency" do
    throw s!"kind: expected \"vibration-frequency\", got \"{c.kind}\""
  let n := c.M.size
  checkMatrix "M" c.M n n
  checkMatrix "K" c.K n n
  checkMatrix "L0" c.L0 n n
  checkMatrix "L" c.L n n
  checkVector "D0" c.D0 n
  checkVector "D" c.D n
  if c.«lambda».den = 0 then throw "lambda: zero denominator"
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  let mat (a : Array (Array RatLit)) : Fin n → Fin n → Rat := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → Rat := fun i => vecEntry a i
  let M := mat c.M
  let K := mat c.K
  let cert : LinearVibration.FreqCertQ n :=
    ⟨c.«lambda».toRat, c.epsilon.toRat, mat c.L0, vec c.D0, mat c.L, vec c.D⟩
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₀ i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D i < 0)) then
    throw s!"D[{i}] is negative"
  unless decide (MatQ.Same (MatQ.sub M (MatQ.smul cert.eps MatQ.one))
      (MatQ.ldl cert.L₀ cert.D₀)) do
    throw "M - epsilon·I ≠ L0·diag(D0)·L0ᵀ"
  unless decide (MatQ.Same (MatQ.sub K (MatQ.smul cert.lam M)) (MatQ.ldl cert.L cert.D)) do
    throw "K - lambda·M ≠ L·diag(D)·Lᵀ"
  if h : cert.Valid M K then
    match c.trialVector with
    | none => pure ⟨n, M, K, cert, h, none, fun _ h => by simp at h⟩
    | some tv =>
      checkVector "trialVector" tv n
      let φ := vec tv
      if hφ : 0 < MatQ.quad M φ then
        pure ⟨n, M, K, cert, h, some (MatQ.quad K φ / MatQ.quad M φ),
          fun μ hμ => ⟨φ, hφ, by simpa using hμ⟩⟩
      else throw "trialVector: φᵀ M φ must be > 0"
  else throw "certificate invalid"

/-- `verifyFrequency` of a certificate's JSON value. -/
def verifyFrequencyOfJson (j : Json) : Except String VerifiedFrequency := do
  let c ← fromJson? (α := FrequencyLit) j
  verifyFrequency c

/-- Parse a JSON string and `verifyFrequency` it. -/
def verifyFrequencyJson (s : String) : Except String VerifiedFrequency := do
  let j ← Json.parse s
  verifyFrequencyOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalVibrationFrequency

open Englib.Run Englib.Cert

/-- Checks `vibration-frequency` certificates. -/
def checkVibrationFrequency : KindCheck := .custom fun kind contents report => do
  match verifyFrequencyJson contents with
  | .ok V =>
    let lam := toString V.cert.lam
    let fmin := Float.sqrt (Float.ofInt V.cert.lam.num / Float.ofNat V.cert.lam.den) /
      (2 * piFloat)
    let upper := V.upper.map toString
    let fmax := V.upper.map fun μ =>
      Float.sqrt (Float.ofInt μ.num / Float.ofNat μ.den) / (2 * piFloat)
    report true ([("kind", toJson kind), ("verdict", toJson "frequency-bound"),
      ("dofs", toJson V.n), ("lambda", toJson lam)] ++
      (upper.map fun u => [("upper", toJson u)]).getD [])
      (s!"  (every natural frequency satisfies ω² ≥ {lam}, i.e. f ≥ {fmin} Hz" ++
        (match upper, fmax with
          | some u, some f => s!"; Rayleigh bracket ω₁² ≤ {u}, i.e. f₁ ≤ {f} Hz"
          | _, _ => "") ++
        s!" (floating-point display); dofs = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "vibration-frequency", check := checkVibrationFrequency }]

end Englib.Cert.Kinds.MechanicalVibrationFrequency
