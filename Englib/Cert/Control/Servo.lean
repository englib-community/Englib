/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.InvariantEllipsoid

/-!
# Servo certificates (JSON)

A `servo-tracking` certificate claims that a servo `x[k+1] = A x + B u + E d` with the command
`u = u_ff + δ + F (x − r)` keeps every limit on its error `x − r` (following error, correction
of the command) at every step, for every planned motion `r` of the model, with
`|δ|² + |d|² ≤ μ` at every step and an error that starts in the ellipsoid
(`Englib.Control.Servo`). The witness is an invariant ellipsoid of the error system
`e⁺ = (A + B F) e + [B E] (δ, d)`:

```json
{ "kind": "servo-tracking",
  "A": [[...]], "B": [[...]], "E": [[...]], "F": [[...]],
  "P": [[...]], "lambda": {...}, "kappa": {...}, "mu": {...},
  "LM": [[...]], "DM": [...],
  "limits": [ { "name": "following error", "h": [...], "b2": {...},
                "L": [[...]], "D": [...] } ] }
```

with the fields of `dlti-invariant-ellipsoid` for the error system; `LM` is
`(n + m + q) × (n + m + q)`: states, then commands (`δ`), then loads (`d`).

## Main definitions

* `Cert.ServoLit`, `Cert.VerifiedServo`, `Cert.verifyServo`, `Cert.verifyServoJson`.

## Main statements

* In `Meaning`: `Cert.VerifiedServo.limit_le`: every limit on the error holds at every step.

## Tags

certificate, servo, position control, following error, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) servo certificate. -/
structure ServoLit where
  /-- `"servo-tracking"`. -/
  kind : String
  /-- State matrix of the axis, `n × n`. -/
  A : Array (Array RatLit)
  /-- Command matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- Load matrix, `n × q`. -/
  E : Array (Array RatLit)
  /-- Feedback gain on the error, `m × n`. -/
  F : Array (Array RatLit)
  /-- The ellipsoid of errors `eᵀ P e ≤ 1`, `n × n`. -/
  P : Array (Array RatLit)
  /-- Decay factor `λ`. -/
  lambda : RatLit
  /-- Disturbance weight `κ`. -/
  kappa : RatLit
  /-- Bound `μ` on `|δ|² + |d|²` at each step. -/
  mu : RatLit
  /-- Factor of the invariance matrix, `(n + m + q) × (n + m + q)`. -/
  LM : Array (Array RatLit)
  /-- Its diagonal. -/
  DM : Array RatLit
  /-- The limits on the error. -/
  limits : Array EllipsoidLimitLit
  deriving FromJson, ToJson, Repr

/-- Two vectors side by side, `(u, v)`. -/
def appendQ {m q : Nat} (u : Fin m → Rat) (v : Fin q → Rat) (j : Fin (m + q)) : Rat :=
  if h : j.val < m then u ⟨j.val, h⟩ else v ⟨j.val - m, by omega⟩

/-- The error system `e⁺ = (A + B F) e + [B E] w` with the inputs `w = (δ, d)` side by side
(outputs unused). -/
def servoErrorQ {n m q : Nat} (A : Fin n → Fin n → Rat) (B : Fin n → Fin m → Rat)
    (E : Fin n → Fin q → Rat) (F : Fin m → Fin n → Rat) : DLTIQ n (m + q) (m + q) :=
  ⟨MatQ.add A (MatQ.mul B F), fun i => appendQ (B i) (E i), fun _ _ => 0, fun _ _ => 0⟩

/-- A verified servo certificate. -/
structure VerifiedServo where
  /-- Number of states. -/
  n : Nat
  /-- Number of commands. -/
  m : Nat
  /-- Number of loads. -/
  q : Nat
  /-- Number of limits. -/
  p : Nat
  /-- Names of the limits. -/
  names : Fin p → String
  /-- State matrix. -/
  A : Fin n → Fin n → Rat
  /-- Command matrix. -/
  B : Fin n → Fin m → Rat
  /-- Load matrix. -/
  E : Fin n → Fin q → Rat
  /-- Feedback gain. -/
  F : Fin m → Fin n → Rat
  /-- The witness, with the inputs `(δ, d)` side by side (`m + q` of them). -/
  cert : InvariantEllipsoidCertQ n (m + q) p
  /-- **Proof** of validity for the error system `e⁺ = (A + B F) e + [B E] (δ, d)`. -/
  valid : cert.Valid (servoErrorQ A B E F)

section Parse

/-- A rational as a literal. -/
def ratLitOf (x : Rat) : RatLit := ⟨x.num, x.den⟩

/-- A matrix as literals, `r × s`. -/
def matLitOf {r s : Nat} (M : Fin r → Fin s → Rat) : Array (Array RatLit) :=
  (Array.finRange r).map fun i => (Array.finRange s).map fun j => ratLitOf (M i j)

/-- Validate a raw servo certificate. The error system is checked first as a
`dlti-invariant-ellipsoid` certificate, for its messages. -/
def verifyServo (c : ServoLit) : Except String VerifiedServo := do
  unless c.kind = "servo-tracking" do
    throw s!"kind: expected \"servo-tracking\", got \"{c.kind}\""
  let n := c.A.size
  needSome "A" "state" n
  let m := (c.B.getD 0 #[]).size
  let q := (c.E.getD 0 #[]).size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "E" c.E n q
  checkMatrix "F" c.F m n
  let mat {r s : Nat} (a : Array (Array RatLit)) : Fin r → Fin s → Rat :=
    fun i j => entry a i j
  let A : Fin n → Fin n → Rat := mat c.A
  let B : Fin n → Fin m → Rat := mat c.B
  let E : Fin n → Fin q → Rat := mat c.E
  let F : Fin m → Fin n → Rat := mat c.F
  let G := servoErrorQ A B E F
  let lit : InvariantEllipsoidLit := ⟨"dlti-invariant-ellipsoid", matLitOf G.A,
    matLitOf G.B, c.P, c.lambda, c.kappa, c.mu, c.LM, c.DM, c.limits, none⟩
  match verifyInvariantEllipsoid lit with
  | .error e => throw s!"the error system e⁺ = (A + BF) e + [B E] (δ, d) is not proved to \
      stay in the ellipsoid: {e}"
  | .ok _ => pure ()
  let e ← ellipsoidParts lit
  let p := e.q
  let idx : Fin n ⊕ Fin (m + q) → Nat := Sum.elim (·.val) (n + ·.val)
  let H : Fin p → Fin n → Rat := fun j i => vecEntry (c.limits.getD j default).h i
  let lidx : Unit ⊕ Fin n → Nat := Sum.elim (fun _ => 0) (1 + ·.val)
  let lim (j : Fin p) : EllipsoidLimitLit := c.limits.getD j default
  let cert : InvariantEllipsoidCertQ n (m + q) p :=
    ⟨mat c.P, c.lambda.toRat, c.kappa.toRat, c.mu.toRat, fun i j => entry c.LM (idx i) (idx j),
      fun i => vecEntry c.DM (idx i), H, fun j => (lim j).b2.toRat,
      fun j a b => entry (lim j).L (lidx a) (lidx b), fun j a => vecEntry (lim j).D (lidx a)⟩
  if h : cert.Valid G then
    pure ⟨n, m, q, p, fun j => (lim j).name, A, B, E, F, cert, h⟩
  else throw "certificate invalid (internal: the error system differs from its check)"

/-- Parse a JSON string and `verifyServo` it. -/
def verifyServoJson (s : String) : Except String VerifiedServo := do
  verifyServo (← fromJson? (α := ServoLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlServo

open Englib.Run Englib.Cert

/-- Checks `servo-tracking` certificates. -/
def checkServoTracking : KindCheck := .simple fun contents => do
  let V ← verifyServoJson contents
  let sq (r : Rat) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
  let shown := ", ".intercalate ((List.finRange V.p).map fun j =>
    s!"|{V.names j}| ≤ {sq (V.cert.b2 j)}")
  pure ("tracking-bounded",
    s!"  (at every step, for every planned motion of the model, every feedforward error \
      and load with |δ|² + |d|² ≤ {exactText V.cert.mu}, from an error in the ellipsoid: \
      {shown}; ",
    ["the model A, B, E is the real axis, and the planned motion is a motion of it \
        (a mismatch counts in δ)",
      "the bound on the loads and on the feedforward error",
      "no saturation of the motor: the feedforward plus the bound on the correction stays \
        within its limit"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "servo-tracking", check := checkServoTracking,
    help :=
      "  kind = servo-tracking: a servo keeps every limit on its error x - r (following error,\n" ++
      "                          command correction) at every step, for every planned motion r\n" }]

end Englib.Cert.Kinds.ControlServo
