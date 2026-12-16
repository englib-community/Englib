/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Vegard

/-!
# Lattice match certificates (JSON)

A `lattice-match` certificate claims that an alloy of two compound semiconductors (`A₁₋ₓBₓ`) with a
composition `x` has a lattice constant within a tolerance of the substrate's
(`Englib.Materials.Vegard`, Vegard's law): the lattice constant is `(1 − x) a_A + x a_B`, between
those of the two ends.

```json
{ "kind": "lattice-match", "latticeA": {...}, "latticeB": {...}, "composition": {...},
  "substrate": {...}, "tolerance": {...} }
```

Units: one length unit (Å or nm) for the lattice constants and the tolerance; `x` is a fraction.

## Main definitions

* `Cert.LatticeMatchLit`, `Cert.VerifiedLatticeMatch`, `Cert.verifyLatticeMatchJson`.

## Main statements

* `Cert.VerifiedLatticeMatch.matches`: **the alloy matches the substrate within the tolerance**.

## Tags

certificate, JSON, Vegard's law, lattice matching, epitaxy
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LatticeMatchLit where
  /-- Must be `"lattice-match"`. -/
  kind : String
  /-- Lattice constant of compound A. -/
  latticeA : RatLit
  /-- Lattice constant of compound B. -/
  latticeB : RatLit
  /-- Share `x` of compound B. -/
  composition : RatLit
  /-- Lattice constant of the substrate. -/
  substrate : RatLit
  /-- Largest mismatch claimed. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ x ≤ 1` and `|(1 − x) a_A + x a_B − a| ≤ tol`. -/
def LatticeMatchCheck (aA aB x a tol : ℚ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ |Vegard.lattice aA aB x - a| ≤ tol

instance (aA aB x a tol : ℚ) : Decidable (LatticeMatchCheck aA aB x a tol) := by
  unfold LatticeMatchCheck; infer_instance

/-- A verified `lattice-match` certificate. -/
structure VerifiedLatticeMatch where
  /-- Lattice constant of compound A. -/
  aA : ℚ
  /-- Lattice constant of compound B. -/
  aB : ℚ
  /-- Share `x` of compound B. -/
  x : ℚ
  /-- Lattice constant of the substrate. -/
  a : ℚ
  /-- Largest mismatch claimed. -/
  tol : ℚ
  /-- **Proof** of the check. -/
  ok : LatticeMatchCheck aA aB x a tol

/-- **The alloy matches the substrate within the tolerance**, and its lattice constant lies between
those of the two compounds. -/
theorem VerifiedLatticeMatch.matches (V : VerifiedLatticeMatch) (h : V.aA ≤ V.aB) :
    |Vegard.lattice V.aA V.aB V.x - V.a| ≤ V.tol ∧
      V.aA ≤ Vegard.lattice V.aA V.aB V.x ∧ Vegard.lattice V.aA V.aB V.x ≤ V.aB :=
  ⟨V.ok.2.2, Vegard.lattice_mem h V.ok.1 V.ok.2.1⟩

/-- Validate a raw `lattice-match` certificate. -/
def verifyLatticeMatch (cert : LatticeMatchLit) : Except String VerifiedLatticeMatch := do
  unless cert.kind = "lattice-match" do
    throw s!"kind: expected \"lattice-match\", got \"{cert.kind}\""
  checkVector "data" #[cert.latticeA, cert.latticeB, cert.composition, cert.substrate,
    cert.tolerance] 5
  let aA := cert.latticeA.toRat
  let aB := cert.latticeB.toRat
  let x := cert.composition.toRat
  let a := cert.substrate.toRat
  let tol := cert.tolerance.toRat
  if hok : LatticeMatchCheck aA aB x a tol then
    pure ⟨aA, aB, x, a, tol, hok⟩
  else
    unless decide (0 ≤ x ∧ x ≤ 1) do throw "composition: must be between 0 and 1"
    let got := Vegard.lattice aA aB x
    let need := if aB = aA then "" else
      s!" The composition {showShort (Vegard.matching aA aB a)} matches exactly"
    throw s!"lattice: {showShort got}, off the substrate's {showShort a} by \
      {showShort |got - a|}, more than {showShort tol}.{need}"

/-- Parse a JSON string and `verifyLatticeMatch` it. -/
def verifyLatticeMatchJson (s : String) : Except String VerifiedLatticeMatch := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LatticeMatchLit) j
  verifyLatticeMatch cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsLatticeMatch

open Englib.Run Englib.Cert

/-- Checks `lattice-match` certificates. -/
def checkLatticeMatch : KindCheck := .simple fun contents => do
  let V ← verifyLatticeMatchJson contents
  pure ("matched",
    s!"  (lattice {showShort (Vegard.lattice V.aA V.aB V.x)}; ",
    ["Vegard's law: real alloys bow away from the straight line",
      "lattice constants at the growth temperature, or thermal mismatch checked apart"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lattice-match", check := checkLatticeMatch }]

end Englib.Cert.Kinds.MaterialsLatticeMatch
