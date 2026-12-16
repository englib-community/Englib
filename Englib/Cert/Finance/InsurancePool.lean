/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Insurance

/-!
# Insurance pool certificates (JSON)

An `insurance-pool` certificate claims that a pool of `n` independent policies keeps the variance of
the average loss at most a value, and so does any larger pool (`Englib.Finance.Insurance`): the
variance of the average is `v / n`.

```json
{ "kind": "insurance-pool", "variance": {...}, "policies": 1, "maxVariance": {...} }
```

Units: currency² for the variances.

## Main definitions

* `Cert.InsurancePoolLit`, `Cert.VerifiedInsurancePool`, `Cert.verifyInsurancePoolJson`.

## Main statements

* `Cert.VerifiedInsurancePool.variance_le`: **the variance of the average loss is at most the
  claim**, with this pool and any larger one.

## Tags

certificate, JSON, insurance, risk pooling, variance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure InsurancePoolLit where
  /-- Must be `"insurance-pool"`. -/
  kind : String
  /-- Variance of the loss of one policy. -/
  variance : RatLit
  /-- Number of policies. -/
  policies : Nat
  /-- Largest variance of the average loss claimed. -/
  maxVariance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ v`, at least one policy and `v / n ≤ v_max`. -/
def InsurancePoolCheck (v : ℚ) (n : ℕ) (vmax : ℚ) : Prop :=
  0 ≤ v ∧ 0 < n ∧ Insurance.pooledVariance v n ≤ vmax

instance (v : ℚ) (n : ℕ) (vmax : ℚ) : Decidable (InsurancePoolCheck v n vmax) := by
  unfold InsurancePoolCheck; infer_instance

/-- A verified `insurance-pool` certificate. -/
structure VerifiedInsurancePool where
  /-- Variance of the loss of one policy. -/
  v : ℚ
  /-- Number of policies. -/
  n : ℕ
  /-- Largest variance of the average loss claimed. -/
  vmax : ℚ
  /-- **Proof** of the check. -/
  ok : InsurancePoolCheck v n vmax

/-- **The variance of the average loss is at most the claim**, with this pool and any larger one. -/
theorem VerifiedInsurancePool.variance_le (V : VerifiedInsurancePool) {m : ℕ} (h : V.n ≤ m) :
    Insurance.pooledVariance V.v m ≤ V.vmax :=
  (Insurance.pooledVariance_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

/-- Validate a raw `insurance-pool` certificate. -/
def verifyInsurancePool (c : InsurancePoolLit) : Except String VerifiedInsurancePool := do
  unless c.kind = "insurance-pool" do
    throw s!"kind: expected \"insurance-pool\", got \"{c.kind}\""
  checkVector "data" #[c.variance, c.maxVariance] 2
  let v := c.variance.toRat
  let n := c.policies
  let vmax := c.maxVariance.toRat
  if h : InsurancePoolCheck v n vmax then
    pure ⟨v, n, vmax, h⟩
  else
    unless decide (0 ≤ v) do throw "variance: must not be negative"
    unless decide (0 < n) do throw "policies: at least one"
    let need := if vmax ≤ 0 then "" else s!" {(v / vmax).ceil} policies reach it"
    throw s!"pool: variance {showShort (Insurance.pooledVariance v n)}, above the \
      {showShort vmax} claimed.{need}"

/-- Parse a JSON string and `verifyInsurancePool` it. -/
def verifyInsurancePoolJson (s : String) : Except String VerifiedInsurancePool := do
  let j ← Json.parse s
  let c ← fromJson? (α := InsurancePoolLit) j
  verifyInsurancePool c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceInsurancePool

open Englib.Run Englib.Cert

/-- Checks `insurance-pool` certificates. -/
def checkInsurancePool : KindCheck := .simple fun contents => do
  let V ← verifyInsurancePoolJson contents
  pure ("variance-ok",
    s!"  (variance {showShort (Insurance.pooledVariance V.v V.n)}; ",
    ["independent policies with the same variance: correlated losses (storms, floods) pool much \
        less"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "insurance-pool", check := checkInsurancePool }]

end Englib.Cert.Kinds.FinanceInsurancePool
