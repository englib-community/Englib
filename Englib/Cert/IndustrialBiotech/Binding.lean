/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.Biosensor.Defs

/-!
# Binding fraction certificates (JSON)

A `binding-fraction` certificate claims that at least a given share of the sites of an affinity
biosensor (or receptor) is bound at a concentration, and at every higher one
(`Englib.IndustrialBiotech.Biosensor`, Langmuir): the share is `c / (K_D + c)`, below 1.

```json
{ "kind": "binding-fraction", "kd": {...}, "concentration": {...}, "minBound": {...} }
```

Units: one concentration unit for `K_D` and `c`; the share is a fraction.

## Main definitions

* `Cert.BindingLit`, `Cert.VerifiedBinding`, `Cert.verifyBindingJson`.

## Main statements

* `Cert.VerifiedBinding.bound_ge` (in `Englib.Cert.IndustrialBiotech.Binding.Meaning`): **at least
  the share claimed is bound**, at this concentration
  and every higher one.

## Tags

certificate, JSON, Langmuir, binding, biosensor, dissociation constant
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BindingLit where
  /-- Must be `"binding-fraction"`. -/
  kind : String
  /-- Dissociation constant `K_D`. -/
  kd : RatLit
  /-- Concentration of the analyte. -/
  concentration : RatLit
  /-- Smallest share bound claimed. -/
  minBound : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive `K_D`, a non-negative concentration and the share at least the claim. -/
def BindingCheck (KD c f : Rat) : Prop :=
  0 < KD ∧ 0 ≤ c ∧ f ≤ Biosensor.boundQ KD c

instance (KD c f : Rat) : Decidable (BindingCheck KD c f) := by
  unfold BindingCheck; infer_instance

/-- A verified `binding-fraction` certificate. -/
structure VerifiedBinding where
  /-- Dissociation constant `K_D`. -/
  KD : Rat
  /-- Concentration of the analyte. -/
  c : Rat
  /-- Smallest share bound claimed. -/
  f : Rat
  /-- **Proof** of the check. -/
  ok : BindingCheck KD c f

/-- Validate a raw `binding-fraction` certificate. -/
def verifyBinding (cert : BindingLit) : Except String VerifiedBinding := do
  unless cert.kind = "binding-fraction" do
    throw s!"kind: expected \"binding-fraction\", got \"{cert.kind}\""
  checkVector "data" #[cert.kd, cert.concentration, cert.minBound] 3
  let KD := cert.kd.toRat
  let c := cert.concentration.toRat
  let f := cert.minBound.toRat
  if hok : BindingCheck KD c f then
    pure ⟨KD, c, f, hok⟩
  else
    unless decide (0 < KD) do throw "kd: must be positive"
    unless decide (0 ≤ c) do throw "concentration: must not be negative"
    let got := Biosensor.boundQ KD c
    let need := if f < 1 then s!" A concentration of {showShort (KD * f / (1 - f))} reaches it" else
      " No concentration binds every site"
    throw s!"binding: {showShort (got * 100)}% of the sites, less than the {showShort (f * 100)}% \
      claimed.{need}"

/-- `verifyBinding` of a certificate's JSON value. -/
def verifyBindingOfJson (j : Json) : Except String VerifiedBinding := do
  let cert ← fromJson? (α := BindingLit) j
  verifyBinding cert

/-- Parse a JSON string and `verifyBinding` it. -/
def verifyBindingJson (s : String) : Except String VerifiedBinding := do
  let j ← Json.parse s
  verifyBindingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechBinding

open Englib.Run Englib.Cert

/-- Checks `binding-fraction` certificates. -/
def checkBinding : KindCheck := .json fun j => do
  let V ← verifyBindingOfJson j
  pure ("bound",
    s!"  ({showShort (Biosensor.boundQ V.KD V.c * 100)}% bound; ",
    ["Langmuir binding at equilibrium: one kind of site, no rebinding limits",
      "concentration at the surface equal to the bulk one (no depletion)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "binding-fraction", check := checkBinding }]

end Englib.Cert.Kinds.IndustrialBiotechBinding
