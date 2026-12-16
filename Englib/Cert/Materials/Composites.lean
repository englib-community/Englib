/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Composites

/-!
# Composite stiffness certificates (JSON)

A `composite-modulus` certificate claims that the Reuss (equal stress, series) estimate of the
modulus of a composite is at least a given value, and optionally that the Voigt (equal strain,
rule of mixtures) estimate is at most another (`Englib.Materials.Composites`). By Hill's theorem
(R. Hill, "The elastic behaviour of a crystalline aggregate", *Proceedings of the Physical
Society A* 65(5), 349–354, 1952; not formalised here) the true modulus of any
arrangement of the phases lies between the two estimates:

```json
{ "kind": "composite-modulus", "phases": [{"fraction": {...}, "modulus": {...}}, ...],
  "minModulus": {...}, "maxModulus": {...} }
```

Units: any one stress unit for all moduli; fractions by volume, adding up to 1. `maxModulus`
may be left out.

## Main definitions

* `Cert.CompositeLit`, `Cert.VerifiedComposite`, `Cert.verifyCompositeJson`.

## Main statements

* `Cert.VerifiedComposite.min_le_reuss`: **the Reuss estimate is at least `minModulus`**.
* `Cert.VerifiedComposite.voigt_le_max`: the Voigt estimate is at most `maxModulus`.

## Tags

certificate, JSON, composite, rule of mixtures, Voigt, Reuss
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A phase of a composite (raw). -/
structure PhaseLit where
  /-- Volume fraction. -/
  fraction : RatLit
  /-- Modulus. -/
  modulus : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure CompositeLit where
  /-- Must be `"composite-modulus"`. -/
  kind : String
  /-- The phases. -/
  phases : Array PhaseLit
  /-- Smallest modulus claimed. -/
  minModulus : RatLit
  /-- Largest modulus claimed (optional). -/
  maxModulus : Option RatLit := none
  deriving ToJson, Repr

instance : FromJson CompositeLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", phases := ← j.getObjValAs? _ "phases",
           minModulus := ← j.getObjValAs? _ "minModulus",
           maxModulus := ← getOpt j "maxModulus" none }

/-- The check: positive fractions adding up to 1, positive moduli, the Reuss estimate at least
`lo`, and the Voigt estimate at most `hi` when given. -/
def CompositeCheck {n : ℕ} (φ E : Fin n → ℚ) (lo : ℚ) (hi : Option ℚ) : Prop :=
  (∀ i, 0 < φ i) ∧ ∑ i, φ i = 1 ∧ (∀ i, 0 < E i) ∧ lo ≤ Composite.reuss φ E ∧
    ∀ M ∈ hi, Composite.voigt φ E ≤ M

instance {n : ℕ} (φ E : Fin n → ℚ) (lo : ℚ) (hi : Option ℚ) :
    Decidable (CompositeCheck φ E lo hi) := by
  unfold CompositeCheck; infer_instance

/-- A verified `composite-modulus` certificate. -/
structure VerifiedComposite where
  /-- Number of phases. -/
  n : ℕ
  /-- Volume fractions. -/
  φ : Fin n → ℚ
  /-- Moduli. -/
  E : Fin n → ℚ
  /-- Smallest modulus claimed. -/
  lo : ℚ
  /-- Largest modulus claimed. -/
  hi : Option ℚ
  /-- **Proof** of the check. -/
  ok : CompositeCheck φ E lo hi

/-- **The Reuss estimate is at least the modulus claimed**, and at most the Voigt estimate. -/
theorem VerifiedComposite.min_le_reuss (C : VerifiedComposite) :
    C.lo ≤ Composite.reuss C.φ C.E ∧ Composite.reuss C.φ C.E ≤ Composite.voigt C.φ C.E :=
  ⟨C.ok.2.2.2.1, Composite.reuss_le_voigt C.ok.1 C.ok.2.1 C.ok.2.2.1⟩

/-- **The Voigt estimate is at most the largest modulus claimed**, when one is given. -/
theorem VerifiedComposite.voigt_le_max (C : VerifiedComposite) {M : ℚ} (h : C.hi = some M) :
    Composite.voigt C.φ C.E ≤ M :=
  C.ok.2.2.2.2 M (by simp [h])

/-- Validate a raw `composite-modulus` certificate. -/
def verifyComposite (c : CompositeLit) : Except String VerifiedComposite := do
  unless c.kind = "composite-modulus" do
    throw s!"kind: expected \"composite-modulus\", got \"{c.kind}\""
  if c.phases.isEmpty then throw "phases: no phase"
  checkVector "phases" (c.phases.map (·.fraction) ++ c.phases.map (·.modulus) ++
    #[c.minModulus] ++ c.maxModulus.toArray) (2 * c.phases.size + 1 + c.maxModulus.toArray.size)
  let n := c.phases.size
  let φ : Fin n → ℚ := fun i => c.phases[i].fraction.toRat
  let E : Fin n → ℚ := fun i => c.phases[i].modulus.toRat
  let lo := c.minModulus.toRat
  let hi := c.maxModulus.map (·.toRat)
  if h : CompositeCheck φ E lo hi then
    pure ⟨n, φ, E, lo, hi, h⟩
  else
    for i in List.finRange n do
      unless decide (0 < φ i ∧ 0 < E i) do
        throw s!"phases[{i}]: the fraction and the modulus must be positive"
    let total := ∑ i, φ i
    unless decide (total = 1) do
      throw s!"phases: the fractions add up to {exactText total}, not 1"
    let r := Composite.reuss φ E
    unless decide (lo ≤ r) do
      throw s!"minModulus: the Reuss (series) estimate is {showShort r}, below the \
        {showShort lo} claimed{beyondText r lo}; only {showShort r} is sure for any \
        arrangement of the phases"
    let v := Composite.voigt φ E
    throw s!"maxModulus: the Voigt estimate (rule of mixtures) is {showShort v}, above the \
      {showShort (hi.getD 0)} claimed"

/-- Parse a JSON string and `verifyComposite` it. -/
def verifyCompositeJson (s : String) : Except String VerifiedComposite := do
  let j ← Json.parse s
  let c ← fromJson? (α := CompositeLit) j
  verifyComposite c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsComposites

open Englib.Run Englib.Cert

/-- Checks `composite-modulus` certificates. -/
def checkComposite : KindCheck := .simple fun contents => do
  let C ← verifyCompositeJson contents
  pure ("modulus-bounded",
    s!"  (Reuss {showShort (Composite.reuss C.φ C.E)}, Voigt " ++
      s!"{showShort (Composite.voigt C.φ C.E)}; ",
    ["Hill's theorem: the true modulus lies between the two estimates (not formalised)",
      "perfect bonding between the phases; the volume fractions and moduli given"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "composite-modulus", check := checkComposite }]

end Englib.Cert.Kinds.MaterialsComposites
