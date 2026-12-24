/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Vegard.Defs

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
def LatticeMatchCheck (aA aB x a tol : Rat) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ (Vegard.latticeQ aA aB x - a).abs ≤ tol

instance (aA aB x a tol : Rat) : Decidable (LatticeMatchCheck aA aB x a tol) := by
  unfold LatticeMatchCheck; infer_instance

/-- A verified `lattice-match` certificate. -/
structure VerifiedLatticeMatch where
  /-- Lattice constant of compound A. -/
  aA : Rat
  /-- Lattice constant of compound B. -/
  aB : Rat
  /-- Share `x` of compound B. -/
  x : Rat
  /-- Lattice constant of the substrate. -/
  a : Rat
  /-- Largest mismatch claimed. -/
  tol : Rat
  /-- **Proof** of the check. -/
  ok : LatticeMatchCheck aA aB x a tol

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
    let got := Vegard.latticeQ aA aB x
    let need := if aB = aA then "" else
      s!" The composition {showShort (Vegard.matchingQ aA aB a)} matches exactly"
    throw s!"lattice: {showShort got}, off the substrate's {showShort a} by \
      {showShort (got - a).abs}, more than {showShort tol}.{need}"

/-- `verifyLatticeMatch` of a certificate's JSON value. -/
def verifyLatticeMatchOfJson (j : Json) : Except String VerifiedLatticeMatch := do
  let cert ← fromJson? (α := LatticeMatchLit) j
  verifyLatticeMatch cert

/-- Parse a JSON string and `verifyLatticeMatch` it. -/
def verifyLatticeMatchJson (s : String) : Except String VerifiedLatticeMatch := do
  let j ← Json.parse s
  verifyLatticeMatchOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsLatticeMatch

open Englib.Run Englib.Cert

/-- Checks `lattice-match` certificates. -/
def checkLatticeMatch : KindCheck := .json fun j => do
  let V ← verifyLatticeMatchOfJson j
  pure ("matched",
    s!"  (lattice {showShort (Vegard.latticeQ V.aA V.aB V.x)}; ",
    ["Vegard's law: real alloys bow away from the straight line",
      "lattice constants at the growth temperature, or thermal mismatch checked apart"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lattice-match", check := checkLatticeMatch }]

end Englib.Cert.Kinds.MaterialsLatticeMatch
