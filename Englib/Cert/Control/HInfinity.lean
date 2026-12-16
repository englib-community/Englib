/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.HInfinity

/-!
# Bounded-real certificates (JSON): an upper bound on the `H∞` gain

A `dlti-bounded-real` certificate claims that the energy gain from `w` to `z` of
`x[k+1] = A x[k] + B w[k]`, `z[k] = C x[k] + D w[k]` is at most `γ`, with the witness of
`Englib.Control.HInfinity`:

```json
{ "kind": "dlti-bounded-real",
  "A": [[...]], "B": [[...]], "C": [[...]], "D": [[...]],
  "P": [[...]], "gamma2": {...},
  "L0": [[...]], "D0": [...], "LM": [[...]], "DM": [...] }
```

with `P = L0·diag(D0)·L0ᵀ`, `D0 ≥ 0`, and `M = LM·diag(DM)·LMᵀ`, `DM ≥ 0`, where `M` is the
`(n + m) × (n + m)` bounded-real matrix of `P` and `γ²` (states first, then inputs).

## Main definitions

* `Cert.BoundedRealLit`: the raw, untrusted schema.
* `Cert.VerifiedBoundedReal`, `Cert.verifyBoundedReal`, `Cert.verifyBoundedRealJson`.

## Main statements

* `Cert.VerifiedBoundedReal.gain_le`: from rest, `Σ_{k<N} |z[k]|² ≤ γ² Σ_{k<N} |w[k]|²`.
* `Cert.VerifiedBoundedReal.energy_le`: from any start, with `V(x[0])` added.

## Tags

certificate, H-infinity, bounded-real lemma, energy gain, JSON
-/

@[expose] public section

open Englib.Run Matrix Englib.StateSpace

namespace Englib.Cert

/-- Raw (untrusted) bounded-real certificate. -/
structure BoundedRealLit where
  /-- Must be `"dlti-bounded-real"`. -/
  kind : String
  /-- State matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Disturbance input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- Performance output matrix, `p × n`. -/
  C : Array (Array RatLit)
  /-- Feedthrough matrix, `p × m`. -/
  D : Array (Array RatLit)
  /-- Storage matrix, `n × n`. -/
  P : Array (Array RatLit)
  /-- The square of the claimed gain, `γ²`. -/
  gamma2 : RatLit
  /-- Factor of `P`. -/
  L0 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P`. -/
  D0 : Array RatLit
  /-- Factor of the bounded-real matrix, `(n + m) × (n + m)`. -/
  LM : Array (Array RatLit)
  /-- Diagonal of the factorisation of the bounded-real matrix. -/
  DM : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified bounded-real certificate: system, witness, validity proof. -/
structure VerifiedBoundedReal where
  /-- Number of states. -/
  n : ℕ
  /-- Number of disturbance inputs. -/
  m : ℕ
  /-- Number of performance outputs. -/
  p : ℕ
  /-- The system. -/
  G : StateSpace ℚ (Fin n) (Fin m) (Fin p)
  /-- The witness. -/
  cert : BoundedRealCert (Fin n) (Fin m) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid G

/-- From rest, every disturbance and every horizon give
`Σ_{k<N} |z[k]|² ≤ γ² Σ_{k<N} |w[k]|²`: the energy gain is at most `γ`. -/
theorem VerifiedBoundedReal.gain_le (V : VerifiedBoundedReal) (w : ℕ → Fin V.m → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, V.G.outputs 0 w k ⬝ᵥ V.G.outputs 0 w k ≤
      V.cert.gamma2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k :=
  V.valid.gain_le w N

/-- From any starting state `x₀`, the same with the stored energy `V(x₀)` added. -/
theorem VerifiedBoundedReal.energy_le (V : VerifiedBoundedReal) (x₀ : Fin V.n → ℚ)
    (w : ℕ → Fin V.m → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, V.G.outputs x₀ w k ⬝ᵥ V.G.outputs x₀ w k ≤
      quadForm V.cert.P x₀ + V.cert.gamma2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k :=
  V.valid.energy_le x₀ w N

section Parse

/-- Validate a raw bounded-real certificate. -/
def verifyBoundedReal (c : BoundedRealLit) : Except String VerifiedBoundedReal := do
  unless c.kind = "dlti-bounded-real" do
    throw s!"kind: expected \"dlti-bounded-real\", got \"{c.kind}\""
  let n := c.A.size
  let m := (c.B.getD 0 #[]).size
  let p := c.C.size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "C" c.C p n
  checkMatrix "D" c.D p m
  checkMatrix "P" c.P n n
  checkMatrix "L0" c.L0 n n
  checkVector "D0" c.D0 n
  checkMatrix "LM" c.LM (n + m) (n + m)
  checkVector "DM" c.DM (n + m)
  if c.gamma2.den = 0 then throw "gamma2: zero denominator"
  let mat {r s : ℕ} (a : Array (Array RatLit)) : Matrix (Fin r) (Fin s) ℚ :=
    fun i j => entry a i j
  -- the bounded-real matrix lists the states first, then the inputs
  let idx : Fin n ⊕ Fin m → ℕ := Sum.elim (·.val) (n + ·.val)
  let G : StateSpace ℚ (Fin n) (Fin m) (Fin p) := ⟨mat c.A, mat c.B, mat c.C, mat c.D⟩
  let cert : BoundedRealCert (Fin n) (Fin m) ℚ :=
    { P := mat c.P, gamma2 := c.gamma2.toRat, L₀ := mat c.L0,
      D₀ := fun i => vecEntry c.D0 i, L := fun i j => entry c.LM (idx i) (idx j),
      D := fun i => vecEntry c.DM (idx i) }
  -- specific diagnostics first
  unless decide (0 ≤ cert.gamma2) do throw "gamma2 must be ≥ 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₀ i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.range (n + m)).find? (fun i => decide ((vecEntry c.DM i) < 0)) then
    throw s!"DM[{i}] is negative"
  unless decide (cert.P = cert.L₀ * Matrix.diagonal cert.D₀ * cert.L₀ᵀ) do
    throw "P ≠ L0·diag(D0)·L0ᵀ"
  unless decide (brMatrix G cert.P cert.gamma2 = cert.L * Matrix.diagonal cert.D * cert.Lᵀ) do
    throw "the bounded-real matrix of P and gamma2 ≠ LM·diag(DM)·LMᵀ (P does not prove \
      this gain for this system)"
  if h : cert.Valid G then pure ⟨n, m, p, G, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyBoundedReal` it. -/
def verifyBoundedRealJson (s : String) : Except String VerifiedBoundedReal := do
  let j ← Json.parse s
  let c ← fromJson? (α := BoundedRealLit) j
  verifyBoundedReal c

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlHInfinity

open Englib.Run Englib.Cert

/-- Checks `dlti-bounded-real` certificates. -/
def checkDltiBoundedReal : KindCheck := .custom fun kind contents report => do
  match verifyBoundedRealJson contents with
  | .ok V =>
    let g2 := V.cert.gamma2
    let gamma := Float.sqrt (Float.ofInt g2.num / Float.ofNat g2.den)
    report true [("kind", kind), ("verdict", "gain-bounded"), ("states", V.n),
      ("inputs", V.m), ("outputs", V.p), ("gamma2", toString g2),
      ("gammaApprox", toJson gamma)]
      (s!"  (energy gain from w to z at most gamma, gamma^2 = {g2} (gamma ≈ {gamma}): " ++
        s!"from rest, sum |z_k|^2 ≤ gamma^2 sum |w_k|^2 for every disturbance; " ++
        s!"states = {V.n}, inputs = {V.m}, outputs = {V.p})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-bounded-real", check := checkDltiBoundedReal,
    help :=
      "  kind = dlti-bounded-real: energy gain (H-infinity) of x[k+1] = A x + B w, z = C x +" ++
      " D w\n" ++
      "                          is at most gamma (bounded-real lemma)\n" }]

end Englib.Cert.Kinds.ControlHInfinity
