/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Returns

/-!
# Compounded return certificates (JSON)

A `compound-return` certificate claims that two successive returns compound to at least a return
(`Englib.Finance.Returns`): `(1 + r₁)(1 + r₂) − 1`, the same in either order, and never more than
compounding their mean twice.

```json
{ "kind": "compound-return", "first": {...}, "second": {...}, "minReturn": {...} }
```

Units: returns per period, as fractions.

## Main definitions

* `Cert.CompoundReturnLit`, `Cert.VerifiedCompoundReturn`, `Cert.verifyCompoundReturnJson`.

## Main statements

* `Cert.VerifiedCompoundReturn.compound_ge`: **the returns compound to at least the claim**.

## Tags

certificate, JSON, compound return, investment, performance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CompoundReturnLit where
  /-- Must be `"compound-return"`. -/
  kind : String
  /-- First return. -/
  first : RatLit
  /-- Second return. -/
  second : RatLit
  /-- Smallest compounded return claimed. -/
  minReturn : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the compounded return at least the claim. -/
def CompoundReturnCheck (r1 r2 R : ℚ) : Prop :=
  R ≤ Returns.compound r1 r2

instance (r1 r2 R : ℚ) : Decidable (CompoundReturnCheck r1 r2 R) := by
  unfold CompoundReturnCheck; infer_instance

/-- A verified `compound-return` certificate. -/
structure VerifiedCompoundReturn where
  /-- First return. -/
  r1 : ℚ
  /-- Second return. -/
  r2 : ℚ
  /-- Smallest compounded return claimed. -/
  R : ℚ
  /-- **Proof** of the check. -/
  ok : CompoundReturnCheck r1 r2 R

/-- **The returns compound to at least the claim**, in either order, and at most to the mean
compounded twice. -/
theorem VerifiedCompoundReturn.compound_ge (V : VerifiedCompoundReturn) :
    V.R ≤ Returns.compound V.r2 V.r1 ∧ 1 + V.R ≤ (1 + (V.r1 + V.r2) / 2) ^ 2 := by
  have h : V.R ≤ Returns.compound V.r1 V.r2 := V.ok
  refine ⟨Returns.compound_comm V.r1 V.r2 ▸ h, ?_⟩
  linarith [Returns.compound_le V.r1 V.r2]

/-- Validate a raw `compound-return` certificate. -/
def verifyCompoundReturn (cert : CompoundReturnLit) : Except String VerifiedCompoundReturn := do
  unless cert.kind = "compound-return" do
    throw s!"kind: expected \"compound-return\", got \"{cert.kind}\""
  checkVector "data" #[cert.first, cert.second, cert.minReturn] 3
  let r1 := cert.first.toRat
  let r2 := cert.second.toRat
  let R := cert.minReturn.toRat
  if hok : CompoundReturnCheck r1 r2 R then
    pure ⟨r1, r2, R, hok⟩
  else
    let got := Returns.compound r1 r2
    throw s!"return: {showShort (got * 100)}% compounded, less than the {showShort (R * 100)}% \
      claimed"

/-- Parse a JSON string and `verifyCompoundReturn` it. -/
def verifyCompoundReturnJson (s : String) : Except String VerifiedCompoundReturn := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CompoundReturnLit) j
  verifyCompoundReturn cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceCompoundReturn

open Englib.Run Englib.Cert

/-- Checks `compound-return` certificates. -/
def checkCompoundReturn : KindCheck := .simple fun contents => do
  let V ← verifyCompoundReturnJson contents
  pure ("return-ok",
    s!"  ({showShort (Returns.compound V.r1 V.r2 * 100)}%; ",
    ["returns with everything reinvested, over successive periods",
      "fees and taxes are not counted unless they are in the returns given"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "compound-return", check := checkCompoundReturn }]

end Englib.Cert.Kinds.FinanceCompoundReturn
