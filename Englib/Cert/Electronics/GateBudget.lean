/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.QuantumGates

/-!
# Quantum gate error budget certificates (JSON)

A `gate-budget` certificate claims that a quantum circuit of `n` gates, each failing with a
probability `p`, succeeds with at least a given probability, and so does any shorter circuit
(`Englib.Electronics.QuantumGates`): the success is `(1 − p)ⁿ ≥ 1 − n p`, so `n p ≤ 1 − s` is
enough.

```json
{ "kind": "gate-budget", "gates": 1, "errorRate": {...}, "minSuccess": {...} }
```

Units: probabilities.

## Main definitions

* `Cert.GateBudgetLit`, `Cert.VerifiedGateBudget`, `Cert.verifyGateBudgetJson`.

## Main statements

* `Cert.VerifiedGateBudget.success_ge`: **the circuit succeeds at least with the probability
  claimed**, and so does any shorter one.

## Tags

certificate, JSON, quantum computing, gate error, error budget
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure GateBudgetLit where
  /-- Must be `"gate-budget"`. -/
  kind : String
  /-- Number of gates. -/
  gates : Nat
  /-- Error probability of one gate. -/
  errorRate : RatLit
  /-- Smallest success probability claimed. -/
  minSuccess : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ p ≤ 1` and `n p ≤ 1 − s`. -/
def GateBudgetCheck (n : ℕ) (p s : ℚ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ n * p ≤ 1 - s

instance (n : ℕ) (p s : ℚ) : Decidable (GateBudgetCheck n p s) := by
  unfold GateBudgetCheck; infer_instance

/-- A verified `gate-budget` certificate. -/
structure VerifiedGateBudget where
  /-- Number of gates. -/
  n : ℕ
  /-- Error probability of one gate. -/
  p : ℚ
  /-- Smallest success probability claimed. -/
  s : ℚ
  /-- **Proof** of the check. -/
  ok : GateBudgetCheck n p s

/-- **The circuit succeeds at least with the probability claimed**, and so does any shorter one. -/
theorem VerifiedGateBudget.success_ge (V : VerifiedGateBudget) {m : ℕ} (h : m ≤ V.n) :
    V.s ≤ QuantumGates.success V.p m :=
  (QuantumGates.budget V.ok.2.1 V.ok.2.2).trans (QuantumGates.success_anti V.ok.1 V.ok.2.1 h)

/-- Validate a raw `gate-budget` certificate. -/
def verifyGateBudget (cert : GateBudgetLit) : Except String VerifiedGateBudget := do
  unless cert.kind = "gate-budget" do
    throw s!"kind: expected \"gate-budget\", got \"{cert.kind}\""
  checkVector "data" #[cert.errorRate, cert.minSuccess] 2
  let n := cert.gates
  let p := cert.errorRate.toRat
  let s := cert.minSuccess.toRat
  if hok : GateBudgetCheck n p s then
    pure ⟨n, p, s, hok⟩
  else
    unless decide (0 ≤ p ∧ p ≤ 1) do throw "errorRate: must be between 0 and 1"
    throw s!"budget: {n} gates at {showShort p} use {showShort (n * p)} of error, more than the \
      {showShort (1 - s)} allowed. At most {((1 - s) / p).floor} gates fit"

/-- Parse a JSON string and `verifyGateBudget` it. -/
def verifyGateBudgetJson (s : String) : Except String VerifiedGateBudget := do
  let j ← Json.parse s
  let cert ← fromJson? (α := GateBudgetLit) j
  verifyGateBudget cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsGateBudget

open Englib.Run Englib.Cert

/-- Checks `gate-budget` certificates. -/
def checkGateBudget : KindCheck := .simple fun contents => do
  let V ← verifyGateBudgetJson contents
  pure ("budget-ok",
    s!"  (error budget {showShort (V.n * V.p)}; ",
    ["independent gate errors, each failing the run: correlated errors and leakage are not covered",
      "no error correction: with it, a logical error rate replaces p"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "gate-budget", check := checkGateBudget }]

end Englib.Cert.Kinds.ElectronicsGateBudget
