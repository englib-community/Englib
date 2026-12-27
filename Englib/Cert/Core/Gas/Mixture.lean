/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Gas.Mixture.Defs

/-!
# Gas heating certificates (JSON)

A `gas-heating` certificate claims the heat taken by a flow of an ideal gas mixture warmed (or
cooled) at constant pressure, and optionally its entropy change, within a tolerance, with the
NASA Glenn coefficients of `Englib.Core.Gas.Nasa`:

```json
{ "kind": "gas-heating", "composition": [{"gas": "N2", "fraction": {...}}, ...],
  "flow": {...}, "t1": {...}, "t2": {...}, "heat": {...}, "tolerance": {...},
  "p1": {...}, "p2": {...}, "entropy": {...}, "entropyTolerance": {...} }
```

Units: mol/s, K, W, W/K; the pressures in any one unit (only their ratio counts). The last four
fields are optional, and go together.

## Main definitions

* `Cert.GasHeatingLit`, `Cert.VerifiedGasHeating`, `Cert.verifyGasHeatingJson`.

## Main statements

* `Cert.VerifiedGasHeating.heat_near`: **the heat is within the tolerance of the claim**.
* `Cert.VerifiedGasEntropy.entropy_near`: the same for the entropy change.

## Tags

certificate, JSON, ideal gas, heating, entropy, NASA polynomials
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A gas of a mixture (raw). -/
structure GasPartLit where
  /-- Chemical formula, as in `Gas.catalog` (`"N2"`, `"CO2"`, …). -/
  gas : String
  /-- Mole fraction. -/
  fraction : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) gas heating certificate. -/
structure GasHeatingLit where
  /-- `"gas-heating"`. -/
  kind : String
  /-- The gases and their mole fractions (adding up to 1). -/
  composition : Array GasPartLit
  /-- Molar flow, mol/s. -/
  flow : RatLit
  /-- Inlet temperature, K. -/
  t1 : RatLit
  /-- Outlet temperature, K. -/
  t2 : RatLit
  /-- Heat claimed, W (negative when the gas is cooled). -/
  heat : RatLit
  /-- Tolerance on the heat, W. -/
  tolerance : RatLit
  /-- Inlet pressure (optional). -/
  p1 : Option RatLit := none
  /-- Outlet pressure (optional). -/
  p2 : Option RatLit := none
  /-- Entropy change claimed, W/K (optional). -/
  entropy : Option RatLit := none
  /-- Tolerance on the entropy change, W/K (optional). -/
  entropyTolerance : Option RatLit := none
  deriving ToJson, Repr

instance : FromJson GasHeatingLit where
  fromJson? j := do
    let opt (k : String) : Except String (Option RatLit) := getOpt j k none
    pure { kind := ← j.getObjValAs? _ "kind", composition := ← j.getObjValAs? _ "composition",
           flow := ← j.getObjValAs? _ "flow", t1 := ← j.getObjValAs? _ "t1",
           t2 := ← j.getObjValAs? _ "t2", heat := ← j.getObjValAs? _ "heat",
           tolerance := ← j.getObjValAs? _ "tolerance", p1 := ← opt "p1", p2 := ← opt "p2",
           entropy := ← opt "entropy", entropyTolerance := ← opt "entropyTolerance" }

/-- The heat of a flow `n` of the mixture `m`, lower bound, W. -/
def gasHeatLo (m : List (Gas.Species × Rat)) (n T1 T2 : Rat) : Rat := n * Gas.R * Gas.dhLoQ m T1 T2

/-- The heat of a flow `n` of the mixture `m`, upper bound, W. -/
def gasHeatHi (m : List (Gas.Species × Rat)) (n T1 T2 : Rat) : Rat := n * Gas.R * Gas.dhHiQ m T1 T2

/-- A verified entropy change of a gas heating certificate. -/
structure VerifiedGasEntropy (m : List (Gas.Species × Rat)) (n T1 T2 : Rat) where
  /-- Inlet pressure. -/
  p1 : Rat
  /-- Outlet pressure. -/
  p2 : Rat
  /-- Entropy change claimed, W/K. -/
  entropy : Rat
  /-- Its tolerance, W/K. -/
  tol : Rat
  /-- The logarithm bounds apply to the pressure ratio. -/
  hp : Gas.Nasa7.LogOkQ (p2 / p1)
  /-- **Checked**: the lower bound is within the tolerance. -/
  hlo : entropy - tol ≤ n * Gas.R * Gas.dsLoQ m T1 T2 p1 p2
  /-- **Checked**: the upper bound is within the tolerance. -/
  hhi : n * Gas.R * Gas.dsHiQ m T1 T2 p1 p2 ≤ entropy + tol

/-- A verified gas heating certificate. -/
structure VerifiedGasHeating where
  /-- The mixture: gases and mole fractions. -/
  m : List (Gas.Species × Rat)
  /-- Molar flow, mol/s. -/
  n : Rat
  /-- Inlet temperature, K. -/
  T1 : Rat
  /-- Outlet temperature, K. -/
  T2 : Rat
  /-- Heat claimed, W. -/
  heat : Rat
  /-- Its tolerance, W. -/
  tol : Rat
  /-- **Checked**: no negative fraction. -/
  hy : ∀ p ∈ m, 0 ≤ p.2
  /-- **Checked**: the fractions add up to 1. -/
  hsum : (m.map (·.2)).sum = 1
  /-- **Checked**: both temperatures lie in a range of every gas. -/
  hcov : ∀ p ∈ m, p.1.Covers T1 ∧ p.1.Covers T2
  /-- **Checked**: the flow is not negative. -/
  hn : 0 ≤ n
  /-- The logarithm bounds apply at both temperatures. -/
  h1 : Gas.Nasa7.LogOkQ T1
  /-- The logarithm bounds apply at both temperatures. -/
  h2 : Gas.Nasa7.LogOkQ T2
  /-- **Checked**: the lower bound is within the tolerance. -/
  hlo : heat - tol ≤ gasHeatLo m n T1 T2
  /-- **Checked**: the upper bound is within the tolerance. -/
  hhi : gasHeatHi m n T1 T2 ≤ heat + tol
  /-- The entropy change, when claimed. -/
  entropy : Option (VerifiedGasEntropy m n T1 T2)

/-- The names of the gases of the catalog, for messages. -/
@[macro_inline] def gasNames : String := ", ".intercalate (Gas.catalog.map (·.name))

/-- The temperature ranges of a gas, for messages. -/
def gasRangeText (g : Gas.Species) : String :=
  match g.pieces.head?, g.pieces.getLast? with
  | some a, some b => s!"{showShort a.tlo} K to {showShort b.thi} K"
  | _, _ => "none"

/-- Check the entropy part of a certificate. -/
def verifyGasEntropy (m : List (Gas.Species × Rat)) (n T1 T2 : Rat) (p1 p2 s tol : Rat) :
    Except String (VerifiedGasEntropy m n T1 T2) := do
  unless decide (0 < p1 ∧ 0 < p2) do throw "p1, p2: the pressures must be positive"
  unless decide (0 ≤ tol) do throw "entropyTolerance: must not be negative"
  let lo := n * Gas.R * Gas.dsLoQ m T1 T2 p1 p2
  let hi := n * Gas.R * Gas.dsHiQ m T1 T2 p1 p2
  if h : Gas.Nasa7.LogOkQ (p2 / p1) ∧ s - tol ≤ lo ∧ hi ≤ s + tol then
    pure ⟨p1, p2, s, tol, h.1, h.2.1, h.2.2⟩
  else
    unless decide (Gas.Nasa7.LogOkQ (p2 / p1)) do
      throw "p1, p2: the pressure ratio is outside what the logarithm bounds handle"
    throw s!"entropy: the entropy change lies between {showShort lo} and {showShort hi} W/K, \
      which is not within {showShort tol} W/K of the {showShort s} W/K claimed{beyondText s lo}"

/-- Validate a raw gas heating certificate. -/
def verifyGasHeating (c : GasHeatingLit) : Except String VerifiedGasHeating := do
  unless c.kind = "gas-heating" do
    throw s!"kind: expected \"gas-heating\", got \"{c.kind}\""
  checkVector "data" #[c.flow, c.t1, c.t2, c.heat, c.tolerance] 5
  if c.composition.isEmpty then throw "composition: no gas"
  let m ← c.composition.toList.mapM fun p => do
    if p.fraction.den == 0 then throw s!"composition: {p.gas}: zero denominator"
    match Gas.Species.find? p.gas Gas.catalog with
    | some g => pure (g, p.fraction.toRat)
    | none => throw s!"composition: \"{p.gas}\" is not in the catalog of gases ({gasNames})"
  let n := c.flow.toRat
  let T1 := c.t1.toRat
  let T2 := c.t2.toRat
  let heat := c.heat.toRat
  let tol := c.tolerance.toRat
  for p in m do
    unless decide (0 ≤ p.2) do
      throw s!"composition: {p.1.name} has a negative fraction ({showShort p.2})"
    for (name, T) in [("t1", T1), ("t2", T2)] do
      unless decide (p.1.Covers T) do
        throw s!"{name}: {showShort T} K is outside the range of the coefficients of \
          {p.1.name} ({gasRangeText p.1})"
  let total := (m.map (·.2)).sum
  unless decide (total = 1) do
    throw s!"composition: the fractions add up to {exactText total}, not 1"
  unless decide (0 ≤ n) do throw "flow: must not be negative"
  unless decide (0 ≤ tol) do throw "tolerance: must not be negative"
  let lo := gasHeatLo m n T1 T2
  let hi := gasHeatHi m n T1 T2
  let entropy ← match c.p1, c.p2, c.entropy, c.entropyTolerance with
    | none, none, none, none => pure none
    | some p1, some p2, some s, some t => do
      checkVector "entropy data" #[p1, p2, s, t] 4
      some <$> verifyGasEntropy m n T1 T2 p1.toRat p2.toRat s.toRat t.toRat
    | _, _, _, _ => throw "p1, p2, entropy, entropyTolerance: give all four or none"
  if h : (∀ p ∈ m, 0 ≤ p.2) ∧ (m.map (·.2)).sum = 1 ∧
      (∀ p ∈ m, p.1.Covers T1 ∧ p.1.Covers T2) ∧ 0 ≤ n ∧ Gas.Nasa7.LogOkQ T1 ∧
      Gas.Nasa7.LogOkQ T2 ∧ heat - tol ≤ lo ∧ hi ≤ heat + tol then
    pure ⟨m, n, T1, T2, heat, tol, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, entropy⟩
  else
    unless decide (Gas.Nasa7.LogOkQ T1 ∧ Gas.Nasa7.LogOkQ T2) do
      throw "t1, t2: outside what the logarithm bounds handle"
    throw s!"heat: the gas takes between {showShort lo} and {showShort hi} W, which is not \
      within {showShort tol} W of the {showShort heat} W claimed{beyondText heat lo}"

/-- `verifyGasHeating` of a certificate's JSON value. -/
def verifyGasHeatingOfJson (j : Json) : Except String VerifiedGasHeating := do
  let c ← fromJson? (α := GasHeatingLit) j
  verifyGasHeating c

/-- Parse a JSON string and `verifyGasHeating` it. -/
def verifyGasHeatingJson (s : String) : Except String VerifiedGasHeating := do
  let j ← Json.parse s
  verifyGasHeatingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreGasMixture

open Englib.Run Englib.Cert

/-- Checks `gas-heating` certificates. -/
def checkGasHeating : KindCheck := .json fun j => do
  let V ← verifyGasHeatingOfJson j
  let lo := gasHeatLo V.m V.n V.T1 V.T2
  let hi := gasHeatHi V.m V.n V.T1 V.T2
  let ent := match V.entropy with
    | some E => s!"; entropy change within {showShort E.tol} W/K of {showShort E.entropy} W/K"
    | none => ""
  pure ("heat-ok",
    s!"  (heat between {showShort lo} and {showShort hi} W, within {showShort V.tol} W of " ++
      s!"{showShort V.heat} W{ent}; ",
    ["ideal gases and ideal mixing (low pressure, no condensation)",
      "the NASA Glenn coefficients (McBride, Zehe and Gordon, NASA TP-2002-211556)",
      "the flow, temperatures and composition given"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "gas-heating", check := checkGasHeating,
    help := "heat (and entropy change) of an ideal gas mixture, NASA Glenn polynomials" }]

end Englib.Cert.Kinds.CoreGasMixture
