/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.ResponseTime

/-!
# Response-time certificates (JSON)

A `response-time-jitter` certificate claims that the loop `x[t+1] = A x[t] + B K x[held t]` is
exponentially stable for **every** sequence of response times of the control task in
`(0, R]`, where `R` is a bound from a timing analysis and the actuator applies the latest
command ready at each sampling instant (`Englib.Control.ResponseTime`):

```json
{ "kind": "response-time-jitter",
  "A": [[...]], "B": [[...]], "K": [[...]],
  "period": {...}, "maxResponseTime": {...},
  "P": [[...]], "epsilon": {...}, "rho": {...}, "L1": [[...]], "D1": [...],
  "modes": [ { "L2": [[...]], "D2": [...] } ] }
```

The checker computes the largest delay `D = ⌈maxResponseTime / period⌉` samples and builds the
`D` modes of `StateSpace.jitterLoop A B K D` itself: the state is `x` (`n` entries) and the last
`D` commands (`m` each), `n + D·m` in all, in that order. `P` and the factors are of that size;
`modes[d]` is for a delay of `d + 1` samples. As for `dlti-switched-lyapunov`,
`P − εI = L1·diag(D1)·L1ᵀ` and `ρP − M_dᵀPM_d = L2_d·diag(D2_d)·L2_dᵀ`.

## Main definitions

* `Cert.ResponseTimeLit`, `Cert.VerifiedResponseTime`, `Cert.verifyResponseTimeJson`.

## Main statements

* `Cert.VerifiedResponseTime.sq_le`: every state from step `D` on decays as `ρᵏ`, for every
  sequence of response times in `(0, R]`.

## Tags

certificate, JSON, response time, jitter, sampled-data control
-/

@[expose] public section

open Englib.Run Matrix

namespace Englib.Cert

/-- The factorisation for one delay (raw). -/
structure ResponseTimeModeLit where
  /-- Factor of `ρ P − M_dᵀ P M_d`. -/
  L2 : Array (Array RatLit)
  /-- Its diagonal. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) response-time certificate. -/
structure ResponseTimeLit where
  /-- `"response-time-jitter"`. -/
  kind : String
  /-- Plant state matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Plant input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- State feedback `u = K x`, `m × n`. -/
  K : Array (Array RatLit)
  /-- Sampling period `h > 0`. -/
  period : RatLit
  /-- Bound `R > 0` on the response time. -/
  maxResponseTime : RatLit
  /-- The common Lyapunov matrix, `(n + D m) × (n + D m)`. -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- `0 ≤ ρ < 1`. -/
  rho : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Its diagonal. -/
  D1 : Array RatLit
  /-- One per delay `1, …, D`. -/
  modes : Array ResponseTimeModeLit
  deriving FromJson, ToJson, Repr

/-- A verified response-time certificate. -/
structure VerifiedResponseTime where
  /-- Number of states. -/
  n : ℕ
  /-- Number of commands. -/
  m : ℕ
  /-- Plant state matrix. -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- Plant input matrix. -/
  B : Matrix (Fin n) (Fin m) ℚ
  /-- State feedback. -/
  K : Matrix (Fin m) (Fin n) ℚ
  /-- Sampling period. -/
  h : ℚ
  /-- Bound on the response time. -/
  R : ℚ
  /-- **Proof** that the period is positive. -/
  hh : 0 < h
  /-- The witness. -/
  cert : StateSpace.SwitchedLyapunovCert (Fin (ResponseTime.delaySamples h R))
    (Fin n ⊕ Fin (ResponseTime.delaySamples h R) × Fin m) ℚ
  /-- **Proof** of validity for every delay. -/
  valid : cert.Valid (StateSpace.jitterLoop A B K (ResponseTime.delaySamples h R))

/-- **Stable for every sequence of response times**: if every response time is in `(0, R]` and
the actuator applies the latest command ready at each sample, every state from step
`D = ⌈R / h⌉` on obeys `x[k+D]ᵢ² ≤ ρᵏ V(z[0]) / ε`. -/
theorem VerifiedResponseTime.sq_le (V : VerifiedResponseTime) {r : ℕ → ℚ}
    (hr : ∀ k, 0 < r k ∧ r k ≤ V.R) {x : ℕ → Fin V.n → ℚ}
    (hx : ∀ t, ResponseTime.delaySamples V.h V.R ≤ t → x (t + 1) = V.A *ᵥ x t +
      V.B *ᵥ (V.K *ᵥ x (ResponseTime.held (fun k => ResponseTime.delaySamples V.h (r k)) t)))
    (k : ℕ) (i : Fin V.n) :
    x (k + ResponseTime.delaySamples V.h V.R) i ^ 2 ≤ V.cert.rho ^ k *
      quadForm V.cert.P (StateSpace.jitterState V.K (ResponseTime.delaySamples V.h V.R) x 0) /
        V.cert.eps :=
  ResponseTime.responseTime_sq_le V.hh V.valid hr hx k i

/-- Validate a raw response-time certificate. -/
def verifyResponseTime (c : ResponseTimeLit) : Except String VerifiedResponseTime := do
  unless c.kind = "response-time-jitter" do
    throw s!"kind: expected \"response-time-jitter\", got \"{c.kind}\""
  let n := c.A.size
  let m := c.K.size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "K" c.K m n
  checkVector "period, maxResponseTime, epsilon, rho"
    #[c.period, c.maxResponseTime, c.epsilon, c.rho] 4
  let h := c.period.toRat
  let R := c.maxResponseTime.toRat
  unless 0 < h do throw s!"period = {showShort h} must be positive"
  unless 0 < R do throw s!"maxResponseTime = {showShort R} must be positive"
  let D := ResponseTime.delaySamples h R
  let N := n + D * m
  unless c.modes.size = D do
    throw s!"a response time up to {showShort R} with a period of {showShort h} gives delays \
      of 1 to {D} samples, so {D} modes are needed; got {c.modes.size}"
  checkMatrix "P" c.P N N
  checkMatrix "L1" c.L1 N N
  checkVector "D1" c.D1 N
  for md in c.modes, d in [0:D] do
    checkMatrix s!"modes[{d}].L2" md.L2 N N
    checkVector s!"modes[{d}].D2" md.D2 N
  let idx : Fin n ⊕ Fin D × Fin m → ℕ := Sum.elim (·.val) (fun p => n + p.1.val * m + p.2.val)
  let mat (a : Array (Array RatLit)) : Matrix (Fin n ⊕ Fin D × Fin m)
      (Fin n ⊕ Fin D × Fin m) ℚ := fun i j => entry a (idx i) (idx j)
  let vec (a : Array RatLit) : Fin n ⊕ Fin D × Fin m → ℚ := fun i => vecEntry a (idx i)
  let A : Matrix (Fin n) (Fin n) ℚ := fun i j => entry c.A i j
  let B : Matrix (Fin n) (Fin m) ℚ := fun i j => entry c.B i j
  let K : Matrix (Fin m) (Fin n) ℚ := fun i j => entry c.K i j
  let M := StateSpace.jitterLoop A B K D
  let cert : StateSpace.SwitchedLyapunovCert (Fin D) (Fin n ⊕ Fin D × Fin m) ℚ :=
    { P := mat c.P, eps := c.epsilon.toRat, rho := c.rho.toRat, L₁ := mat c.L1,
      D₁ := vec c.D1, L₂ := fun d => mat (c.modes.getD d default).L2,
      D₂ := fun d => vec (c.modes.getD d default).D2 }
  unless 0 < cert.eps do throw "epsilon must be > 0"
  unless 0 ≤ cert.rho ∧ cert.rho < 1 do throw "rho must satisfy 0 ≤ rho < 1"
  if let some i := (List.range N).find? (fun i => decide (vecEntry c.D1 i < 0)) then
    throw s!"D1[{i}] is negative"
  unless decide (cert.P - cert.eps • 1 = cert.L₁ * Matrix.diagonal cert.D₁ * cert.L₁ᵀ) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  for d in List.finRange D do
    let md := c.modes.getD d default
    if let some i := (List.range N).find? (fun i => decide (vecEntry md.D2 i < 0)) then
      throw s!"modes[{d}].D2[{i}] is negative: with a delay of {d.val + 1} samples, V may not \
        shrink by rho = {showShort cert.rho} (the loop may not be stable with that delay, or rho \
        is too small for this P)"
    unless decide (cert.rho • cert.P - (M d)ᵀ * cert.P * M d =
        cert.L₂ d * Matrix.diagonal (cert.D₂ d) * (cert.L₂ d)ᵀ) do
      throw s!"modes[{d}] (a delay of {d.val + 1} samples): rho·P - Mᵀ·P·M ≠ \
        L2·diag(D2)·L2ᵀ (the factorisation does not fit this delay's loop: another A, B, K \
        or order of the commands)"
  if h' : 0 < h then
    if hv : cert.Valid M then pure ⟨n, m, A, B, K, h, R, h', cert, hv⟩
    else throw "certificate invalid"
  else throw "period must be positive"

/-- Parse a JSON string and `verifyResponseTime` it. -/
def verifyResponseTimeJson (s : String) : Except String VerifiedResponseTime := do
  let j ← Json.parse s
  let c ← fromJson? (α := ResponseTimeLit) j
  verifyResponseTime c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlResponseTime

open Englib.Run Englib.Cert

/-- Checks `response-time-jitter` certificates. -/
def checkResponseTime : KindCheck := .custom fun kind contents report => do
  match verifyResponseTimeJson contents with
  | .ok V =>
    let D := ResponseTime.delaySamples V.h V.R
    let evidence := ["the plant model A, B", "every response time of the control task is in " ++
      s!"(0, {showShort V.R}] (a worst-case timing analysis)",
      "the actuator applies the latest command ready at each sampling instant"]
    report true [("kind", kind), ("verdict", "stable-for-every-response-time"),
      ("states", V.n), ("commands", V.m), ("largestDelay", D), ("rho", toString V.cert.rho),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (exponentially stable for every sequence of response times up to " ++
        s!"{showShort V.R} with period {showShort V.h}: delays of 1 to {D} samples, " ++
        s!"V shrinks by rho = {showShort V.cert.rho} at every step; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "response-time-jitter", check := checkResponseTime,
    help :=
      "  kind = response-time-jitter: the loop is stable for every response time of the\n" ++
      "                          control task up to a bound (delays and jitter)\n" }]

end Englib.Cert.Kinds.ControlResponseTime
