/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Washing

/-!
# Washing stage certificates (JSON)

A `wash-stages` certificate claims that washing solids a number of times leaves at most a share of
the solution, and so with more water per wash (`Englib.Resources.Washing`): each ideal wash with the
ratio `r` of water to retained liquor leaves `1 / (1 + r)` of it.

```json
{ "kind": "wash-stages", "ratio": {...}, "washes": 1, "maxLeft": {...} }
```

Units: ratios and shares have none.

## Main definitions

* `Cert.WashStagesLit`, `Cert.VerifiedWashStages`, `Cert.verifyWashStagesJson`.

## Main statements

* `Cert.VerifiedWashStages.within`: **at most the share claimed is left**.

## Tags

certificate, JSON, washing, solid-liquid separation, hydrometallurgy
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WashStagesLit where
  /-- Must be `"wash-stages"`. -/
  kind : String
  /-- Wash water over retained liquor. -/
  ratio : RatLit
  /-- Number of washes. -/
  washes : Nat
  /-- Largest share left claimed. -/
  maxLeft : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a ratio not negative and the share left at most the claim. -/
def WashStagesCheck (r : ℚ) (n : ℕ) (f : ℚ) : Prop :=
  0 ≤ r ∧ Washing.left r n ≤ f

instance (r : ℚ) (n : ℕ) (f : ℚ) : Decidable (WashStagesCheck r n f) := by
  unfold WashStagesCheck; infer_instance

/-- A verified `wash-stages` certificate. -/
structure VerifiedWashStages where
  /-- Wash water over retained liquor. -/
  r : ℚ
  /-- Number of washes. -/
  n : ℕ
  /-- Largest share left claimed. -/
  f : ℚ
  /-- **Proof** of the check. -/
  ok : WashStagesCheck r n f

/-- **At most the share claimed is left**, and so with more water per wash. -/
theorem VerifiedWashStages.within (V : VerifiedWashStages) {r' : ℚ} (h : V.r ≤ r') :
    Washing.left r' V.n ≤ V.f :=
  (Washing.left_anti V.ok.1 h V.n).trans V.ok.2

/-- Validate a raw `wash-stages` certificate. -/
def verifyWashStages (cert : WashStagesLit) : Except String VerifiedWashStages := do
  unless cert.kind = "wash-stages" do
    throw s!"kind: expected \"wash-stages\", got \"{cert.kind}\""
  checkVector "data" #[cert.ratio, cert.maxLeft] 2
  let r := cert.ratio.toRat
  let n := cert.washes
  let f := cert.maxLeft.toRat
  if hok : WashStagesCheck r n f then
    pure ⟨r, n, f, hok⟩
  else
    unless decide (0 ≤ r) do throw "ratio: must not be negative"
    throw s!"left: {showShort (Washing.left r n)} after {n} washes, above the {showShort f} \
      claimed. \
      Each more wash divides it by {showShort (1 + r)}"

/-- Parse a JSON string and `verifyWashStages` it. -/
def verifyWashStagesJson (s : String) : Except String VerifiedWashStages := do
  let j ← Json.parse s
  let cert ← fromJson? (α := WashStagesLit) j
  verifyWashStages cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesWashing

open Englib.Run Englib.Cert

/-- Checks `wash-stages` certificates. -/
def checkWashStages : KindCheck := .simple fun contents => do
  let V ← verifyWashStagesJson contents
  pure ("within",
    s!"  (left {showShort (Washing.left V.r V.n)}; ",
    ["ideal mixing at each wash and the same liquor retained each time",
      "counter-current washing does better than this cross-current scheme"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "wash-stages", check := checkWashStages }]

end Englib.Cert.Kinds.ResourcesWashing
