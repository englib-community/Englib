/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.Equilibrium

/-!
# Equilibrium certificates (JSON)

An `chemical-equilibrium` certificate claims that a chemical reaction stops inside a bracket.

```json
{ "kind": "chemical-equilibrium", "start": {}, "reactant": {}, "product": {}, "constant": {},
  "lo": {}, "hi": {} }
```

## Main definitions

* `Cert.ChemicalEquilibriumLit`, `Cert.VerifiedChemicalEquilibrium`,
  `Cert.verifyChemicalEquilibriumJson`.

## Main statements

* `Cert.VerifiedChemicalEquilibrium.mem`, `exists_eq`: what is proved.

## Implementation notes

One reaction, ideal mixture, constant volume and temperature.

## Tags

certificate, JSON, equilibrium
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ChemicalEquilibriumLit where
  /-- Must be `"chemical-equilibrium"`. -/
  kind : String
  /-- Concentrations at the start. -/
  start : Array RatLit
  /-- Number of each reactant. -/
  reactant : Array Nat
  /-- Number of each product. -/
  product : Array Nat
  /-- Equilibrium constant. -/
  constant : RatLit
  /-- Lowest extent. -/
  lo : RatLit
  /-- Highest extent. -/
  hi : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified chemical-equilibrium certificate. -/
structure VerifiedChemicalEquilibrium where
  /-- Number of species. -/
  n : ℕ
  /-- The data. -/
  data : Equilibrium.Bracket n
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **Every equilibrium lies in the bracket.** -/
theorem VerifiedChemicalEquilibrium.mem (V : VerifiedChemicalEquilibrium) {x : ℝ}
    (hx : ∀ i, 0 ≤ Equilibrium.amount V.data.startReal V.data.reactant V.data.product x i)
    (he : Equilibrium.residual V.data.startReal V.data.reactant V.data.product V.data.constant x =
      0) : V.data.lo ≤ x ∧ x ≤ V.data.hi := Equilibrium.Bracket.mem V.ok hx he

/-- **There is an equilibrium** in the bracket. -/
theorem VerifiedChemicalEquilibrium.exists_eq (V : VerifiedChemicalEquilibrium) :
    ∃ x : ℝ, V.data.lo ≤ x ∧ x ≤ V.data.hi ∧ Equilibrium.residual V.data.startReal
      V.data.reactant V.data.product V.data.constant x = 0 := Equilibrium.Bracket.exists_eq V.ok

/-- Validate a raw `chemical-equilibrium` certificate. -/
def verifyChemicalEquilibrium (c : ChemicalEquilibriumLit) :
    Except String VerifiedChemicalEquilibrium := do
  unless c.kind = "chemical-equilibrium" do
    throw s!"kind: expected \"chemical-equilibrium\", got \"{c.kind}\""
  let n := c.start.size
  checkVector "start" c.start n
  checkVector "data" #[c.constant, c.lo, c.hi] 3
  unless c.reactant.size = n do throw s!"reactant: expected {n} entries"
  unless c.product.size = n do throw s!"product: expected {n} entries"
  let p : Equilibrium.Bracket n := ⟨fun i => vecEntry c.start i, fun i => c.reactant.getD i 0,
    fun i => c.product.getD i 0, c.constant.toRat, c.lo.toRat, c.hi.toRat⟩
  if h : p.Check then pure ⟨n, p, h⟩
  else
    unless decide p.Sound do
      throw "data: negative amount, wrong sign, or a species both reactant and product"
    throw "the reaction does not stop inside the bracket"

/-- Parse a JSON string and `verifyChemicalEquilibrium` it. -/
def verifyChemicalEquilibriumJson (s : String) : Except String VerifiedChemicalEquilibrium := do
  let j ← Json.parse s
  let c ← fromJson? (α := ChemicalEquilibriumLit) j
  verifyChemicalEquilibrium c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalEquilibrium

open Englib.Run Englib.Cert

/-- Checks `chemical-equilibrium` certificates. -/
def checkChemicalEquilibrium : KindCheck := .custom fun kind contents report => do
  match verifyChemicalEquilibriumJson contents with
  | .ok V =>
    let evidence :=
      ["equilibrium constant", "ideal mixture"]
    report true [("kind", kind), ("verdict", "inside-bracket"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (extent within [{V.data.lo}, {V.data.hi}]; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "chemical-equilibrium", check := checkChemicalEquilibrium }]

end Englib.Cert.Kinds.ChemicalEquilibrium
