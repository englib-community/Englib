/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.FlameTemperature

/-!
# Flame temperature certificates (JSON)

A `flame-temperature` certificate claims that the adiabatic flame temperature of a fuel burnt
completely in air lies between two temperatures (`Englib.Chemical.FlameTemperature`):

```json
{ "kind": "flame-temperature", "fuel": "CH4", "airRatio": {...},
  "nitrogenPerOxygen": {...}, "inletTemperature": {...}, "low": {...}, "high": {...} }
```

`fuel` is `"CH4"`, `"H2"` or `"CO"`; `airRatio` is the air supplied over the air needed (1 or
more); `nitrogenPerOxygen` the moles of N₂ per mole of O₂ in the air; temperatures in K.

## Main definitions

* `Cert.FlameLit`, `Cert.VerifiedFlame`, `Cert.verifyFlameJson`.

## Main statements

* `Cert.VerifiedFlame.below`, `Cert.VerifiedFlame.above`: **the energy balance brackets the
  flame temperature between `low` and `high`**.

## Tags

certificate, JSON, adiabatic flame temperature, combustion
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FlameLit where
  /-- Must be `"flame-temperature"`. -/
  kind : String
  /-- The fuel: `"CH4"`, `"H2"` or `"CO"`. -/
  fuel : String
  /-- Air supplied over the air needed. -/
  airRatio : RatLit
  /-- Moles of N₂ per mole of O₂ in the air. -/
  nitrogenPerOxygen : RatLit
  /-- Temperature of the fuel and air coming in (K). -/
  inletTemperature : RatLit
  /-- Lowest flame temperature claimed (K). -/
  low : RatLit
  /-- Highest flame temperature claimed (K). -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `flame-temperature` certificate. -/
structure VerifiedFlame where
  /-- The fuel. -/
  f : Flame.Fuel
  /-- Air ratio. -/
  n : ℚ
  /-- N₂ per O₂. -/
  r : ℚ
  /-- Inlet temperature (K). -/
  Tin : ℚ
  /-- Lowest temperature claimed (K). -/
  Tlo : ℚ
  /-- Highest temperature claimed (K). -/
  Thi : ℚ
  /-- **Checked**: at least the air needed. -/
  hn : 1 ≤ n
  /-- **Proof** of the bracket. -/
  ok : Flame.Bracket f n r Tin Tlo Thi

/-- **The flame is at least as hot as `low`**: the products at `low` hold at most the enthalpy
of the reactants. -/
theorem VerifiedFlame.below (V : VerifiedFlame) :
    Gas.hmix (Flame.products V.f V.n V.r) V.Tlo ≤ Gas.hmix (Flame.reactants V.f V.n V.r) V.Tin :=
  V.ok.below

/-- **The flame is at most as hot as `high`**: the products at `high` hold at least the
enthalpy of the reactants. -/
theorem VerifiedFlame.above (V : VerifiedFlame) :
    Gas.hmix (Flame.reactants V.f V.n V.r) V.Tin ≤ Gas.hmix (Flame.products V.f V.n V.r) V.Thi :=
  V.ok.above

/-- Validate a raw `flame-temperature` certificate. -/
def verifyFlame (c : FlameLit) : Except String VerifiedFlame := do
  unless c.kind = "flame-temperature" do
    throw s!"kind: expected \"flame-temperature\", got \"{c.kind}\""
  checkVector "data" #[c.airRatio, c.nitrogenPerOxygen, c.inletTemperature, c.low, c.high] 5
  let some f := Flame.fuels.find? (·.gas.name == c.fuel)
    | throw s!"fuel: \"{c.fuel}\" is not one of the fuels known (CH4, H2, CO)"
  let n := c.airRatio.toRat
  let r := c.nitrogenPerOxygen.toRat
  let Tin := c.inletTemperature.toRat
  let Tlo := c.low.toRat
  let Thi := c.high.toRat
  unless decide (1 ≤ n) do
    throw s!"airRatio: {showShort n} is less air than the fuel needs (1); the combustion would \
      not be complete"
  unless decide (0 ≤ r) do throw "nitrogenPerOxygen: must not be negative"
  for (name, T, l) in [("inletTemperature", Tin, Flame.reactants f n r),
      ("low", Tlo, Flame.products f n r), ("high", Thi, Flame.products f n r)] do
    for p in l do
      unless decide (p.1.Covers T) do
        throw s!"{name}: {showShort T} K is outside the range of the coefficients of \
          {p.1.name}"
  if h : 1 ≤ n ∧ Flame.Bracket f n r Tin Tlo Thi then
    pure ⟨f, n, r, Tin, Tlo, Thi, h.1, h.2⟩
  else
    let hr := Gas.R * Gas.hmixLo (Flame.reactants f n r) Tin
    let pl := Gas.R * Gas.hmixHi (Flame.products f n r) Tlo
    unless decide (pl ≤ hr) do
      throw s!"low: the flame may be colder than {showShort Tlo} K: the products at that \
        temperature may hold more enthalpy than the fuel and air ({showShort pl} J against \
        {showShort hr} J per mole of fuel)"
    let hh := Gas.R * Gas.hmixHi (Flame.reactants f n r) Tin
    let ph := Gas.R * Gas.hmixLo (Flame.products f n r) Thi
    throw s!"high: the flame may be hotter than {showShort Thi} K: the products at that \
      temperature may hold less enthalpy than the fuel and air ({showShort ph} J against \
      {showShort hh} J per mole of fuel)"

/-- Parse a JSON string and `verifyFlame` it. -/
def verifyFlameJson (s : String) : Except String VerifiedFlame := do
  let j ← Json.parse s
  let c ← fromJson? (α := FlameLit) j
  verifyFlame c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalFlameTemperature

open Englib.Run Englib.Cert

/-- Checks `flame-temperature` certificates. -/
def checkFlame : KindCheck := .simple fun contents => do
  let V ← verifyFlameJson contents
  pure ("flame-bracketed",
    s!"  ({V.f.gas.name}, air ratio {showShort V.n}: flame between {showShort V.Tlo} K and " ++
      s!"{showShort V.Thi} K; ",
    ["complete combustion, no dissociation (real flames above about 2000 K are colder)",
      "no heat lost; ideal gases; air of O₂ and N₂ only",
      "the NASA Glenn coefficients (NASA TP-2002-211556)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "flame-temperature", check := checkFlame }]

end Englib.Cert.Kinds.ChemicalFlameTemperature
