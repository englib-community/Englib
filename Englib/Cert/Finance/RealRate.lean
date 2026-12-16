/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.RealRate

/-!
# Real interest rate certificates (JSON)

A `real-rate` certificate claims that a nominal rate with an inflation gives at least a real rate
(`Englib.Finance.RealRate`, Fisher): `r = (i − π) / (1 + π)`, with `(1 + r)(1 + π) = 1 + i`.

```json
{ "kind": "real-rate", "nominal": {...}, "inflation": {...}, "minReal": {...} }
```

Units: rates per period, as fractions.

## Main definitions

* `Cert.RealRateLit`, `Cert.VerifiedRealRate`, `Cert.verifyRealRateJson`.

## Main statements

* `Cert.VerifiedRealRate.real_ge`: **the real rate is at least the claim**.

## Tags

certificate, JSON, real interest rate, inflation, Fisher
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RealRateLit where
  /-- Must be `"real-rate"`. -/
  kind : String
  /-- Nominal rate. -/
  nominal : RatLit
  /-- Inflation over the same period. -/
  inflation : RatLit
  /-- Smallest real rate claimed. -/
  minReal : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `1 + π > 0` and the real rate at least the claim. -/
def RealRateCheck (i p r : ℚ) : Prop :=
  0 < 1 + p ∧ r ≤ RealRate.real i p

instance (i p r : ℚ) : Decidable (RealRateCheck i p r) := by
  unfold RealRateCheck; infer_instance

/-- A verified `real-rate` certificate. -/
structure VerifiedRealRate where
  /-- Nominal rate. -/
  i : ℚ
  /-- Inflation over the same period. -/
  p : ℚ
  /-- Smallest real rate claimed. -/
  r : ℚ
  /-- **Proof** of the check. -/
  ok : RealRateCheck i p r

/-- **The real rate is at least the claim**, and Fisher's relation holds. -/
theorem VerifiedRealRate.real_ge (V : VerifiedRealRate) :
    V.r ≤ RealRate.real V.i V.p ∧ (1 + RealRate.real V.i V.p) * (1 + V.p) = 1 + V.i :=
  ⟨V.ok.2, RealRate.real_mul V.ok.1⟩

/-- Validate a raw `real-rate` certificate. -/
def verifyRealRate (cert : RealRateLit) : Except String VerifiedRealRate := do
  unless cert.kind = "real-rate" do
    throw s!"kind: expected \"real-rate\", got \"{cert.kind}\""
  checkVector "data" #[cert.nominal, cert.inflation, cert.minReal] 3
  let i := cert.nominal.toRat
  let p := cert.inflation.toRat
  let r := cert.minReal.toRat
  if hok : RealRateCheck i p r then
    pure ⟨i, p, r, hok⟩
  else
    unless decide (0 < 1 + p) do throw "inflation: 1 + π must be positive"
    throw s!"real rate: {showShort (RealRate.real i p * 100)}%, less than the \
      {showShort (r * 100)}% claimed"

/-- Parse a JSON string and `verifyRealRate` it. -/
def verifyRealRateJson (s : String) : Except String VerifiedRealRate := do
  let j ← Json.parse s
  let cert ← fromJson? (α := RealRateLit) j
  verifyRealRate cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceRealRate

open Englib.Run Englib.Cert

/-- Checks `real-rate` certificates. -/
def checkRealRate : KindCheck := .simple fun contents => do
  let V ← verifyRealRateJson contents
  pure ("rate-ok",
    s!"  (real {showShort (RealRate.real V.i V.p * 100)}%; ",
    ["nominal rate and inflation over the same period",
      "realised and expected inflation differ: the claim is only as good as the inflation used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "real-rate", check := checkRealRate }]

end Englib.Cert.Kinds.FinanceRealRate
