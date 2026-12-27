/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Vibration.Decay.Defs
public import Englib.Core.Dynamics.Lyapunov.Continuous.Defs

/-!
# Vibration-decay certificates (JSON)

A `vibration-decay` certificate claims that every free vibration of
`M ẍ + C ẋ + K x = 0` decays at least like `e^{−α t}`:

```json
{ "kind": "vibration-decay", "M": [[...]], "C": [[...]], "K": [[...]],
  "Minv": [[...]], "P": [[...]], "epsilon": {...}, "alpha": {...},
  "L1": [[...]], "D1": [...], "L2": [[...]], "D2": [...] }
```

`M`, `C`, `K`, `Minv` are `n × n`; the Lyapunov data `P`, `L1`, `L2` are
`2n × 2n` and `D1`, `D2` have `2n` entries, for the state `(x, ẋ)` in this
order (displacements first). The checker verifies `Minv · M = I` and the
continuous-time Lyapunov certificate (`StateSpace.CTLyapunovCert.Valid`) for
the first-order matrix `[[0, I], [−Minv K, −Minv C]]`.

## Main definitions

* `Cert.DecayLit`: the raw schema; `Cert.VerifiedDecay`.
* `Cert.verifyDecayJson`.

## Main statements

* `Cert.VerifiedDecay.sq_le`: for every real free vibration,
  `x i (t)² ≤ e^{−2αt} V(z(0)) / ε` for `t ≥ 0`.

## Tags

certificate, vibration, decay rate, damping, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) vibration-decay certificate. -/
structure DecayLit where
  /-- Must be `"vibration-decay"`. -/
  kind : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Damping matrix. -/
  C : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Inverse of the mass matrix (checked). -/
  Minv : Array (Array RatLit)
  /-- Lyapunov matrix for the state `(x, ẋ)` (`2n × 2n`). -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- Decay rate `α > 0`. -/
  alpha : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P − ε I`. -/
  D1 : Array RatLit
  /-- Factor of `−(AᵀP + PA) − 2αP`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `−(AᵀP + PA) − 2αP`. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified vibration-decay certificate. -/
structure VerifiedDecay where
  /-- Number of degrees of freedom. -/
  n : Nat
  /-- Mass matrix. -/
  M : Fin n → Fin n → Rat
  /-- Damping matrix. -/
  C : Fin n → Fin n → Rat
  /-- Stiffness matrix. -/
  K : Fin n → Fin n → Rat
  /-- Inverse of the mass matrix. -/
  Minv : Fin n → Fin n → Rat
  /-- The Lyapunov certificate for the first-order system. -/
  cert : CTLyapunovCertQ (Fin n ⊕ Fin n)
  /-- **Proof** that `Minv · M = I`. -/
  hM : MatQ.Same (MatQ.mul Minv M) MatQ.one
  /-- **Proof** of the Lyapunov certificate. -/
  valid : cert.Valid (LinearVibration.firstOrderQ Minv C K)

section Parse

/-- Validate a raw vibration-decay certificate. -/
def verifyDecay (c : DecayLit) : Except String VerifiedDecay := do
  unless c.kind = "vibration-decay" do
    throw s!"kind: expected \"vibration-decay\", got \"{c.kind}\""
  let n := c.M.size
  needSome "M" "unknown" n
  for (a, nm) in [(c.M, "M"), (c.C, "C"), (c.K, "K"), (c.Minv, "Minv")] do
    checkMatrix nm a n n
  for (a, nm) in [(c.P, "P"), (c.L1, "L1"), (c.L2, "L2")] do
    checkMatrix nm a (2 * n) (2 * n)
  checkVector "D1" c.D1 (2 * n)
  checkVector "D2" c.D2 (2 * n)
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  let mat (a : Array (Array RatLit)) : Fin n → Fin n → Rat := fun i j => entry a i j
  let flat : Fin n ⊕ Fin n → Nat := Sum.elim (fun i => i.val) (fun i => n + i.val)
  let mat2 (a : Array (Array RatLit)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Rat :=
    fun p q => entry a (flat p) (flat q)
  let vec2 (a : Array RatLit) : Fin n ⊕ Fin n → Rat := fun p => vecEntry a (flat p)
  let M := mat c.M
  let C := mat c.C
  let K := mat c.K
  let Minv := mat c.Minv
  let cert : CTLyapunovCertQ (Fin n ⊕ Fin n) :=
    { P := mat2 c.P, eps := c.epsilon.toRat, alpha := c.alpha.toRat,
      L₁ := mat2 c.L1, D₁ := vec2 c.D1, L₂ := mat2 c.L2, D₂ := vec2 c.D2 }
  if hM : MatQ.Same (MatQ.mul Minv M) MatQ.one then
    let A := LinearVibration.firstOrderQ Minv C K
    unless decide (0 < cert.eps) do throw "epsilon must be > 0"
    unless decide (0 < cert.alpha) do throw "alpha must be > 0"
    unless decide (MatQ.Same (MatQ.sub cert.P (MatQ.smul cert.eps MatQ.one))
        (MatQ.ldl cert.L₁ cert.D₁)) do
      throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
    unless decide (MatQ.Same (CTLyapunovCertQ.decayMatrix A cert.P cert.alpha)
        (MatQ.ldl cert.L₂ cert.D₂)) do
      throw "-(AᵀP + PA) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ for A = [[0, I], [-Minv K, -Minv C]]"
    if h : cert.Valid A then pure ⟨n, M, C, K, Minv, cert, hM, h⟩
    else throw "certificate invalid (check the signs of D1, D2)"
  else throw "Minv · M ≠ I"

/-- `verifyDecay` of a certificate's JSON value. -/
def verifyDecayOfJson (j : Json) : Except String VerifiedDecay := do
  let c ← fromJson? (α := DecayLit) j
  verifyDecay c

/-- Parse a JSON string and `verifyDecay` it. -/
def verifyDecayJson (s : String) : Except String VerifiedDecay := do
  let j ← Json.parse s
  verifyDecayOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalVibrationDecay

open Englib.Run Englib.Cert

/-- Checks `vibration-decay` certificates. -/
def checkVibrationDecay : KindCheck := .custom fun kind contents report => do
  match verifyDecayJson contents with
  | .ok V =>
    let al := toString V.cert.alpha
    report true [("kind", kind), ("verdict", "decays"), ("dofs", V.n), ("alpha", al)]
      (s!"  (decays: every free vibration decays at least like exp(-{al} t); " ++
        s!"dofs = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "vibration-decay", check := checkVibrationDecay }]

end Englib.Cert.Kinds.MechanicalVibrationDecay
