/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.UnitCheck.Defs
public import Std.Data.HashMap

/-!
# Units of measurement in equations (JSON)

The certificate kind `unit-consistency` (`Englib.Core.UnitCheck`): every equation of a program
has consistent dimensions, and every coefficient is the one its units require.

```json
{ "kind": "unit-consistency",
  "units": [ {"symbol": "rpm", "value": "1/30", "pi": 1, "unit": "s-1"} ],
  "quantities": [ {"name": "v", "unit": "m/s"}, {"name": "v_kmh", "unit": "km/h"},
                  {"name": "n", "unit": "rpm"}, {"name": "omega", "unit": "rad/s"} ],
  "equations": [
    {"name": "speed in km/h", "lhs": "v_kmh",
     "terms": [ {"coefficient": 3.6, "factors": [ {"quantity": "v"} ]} ]},
    {"name": "angular speed", "lhs": "omega",
     "terms": [ {"coefficient": "1/30", "pi": 1,
                 "factors": [ {"quantity": "n"} ]} ]} ] }
```

A unit is written with the symbols of the SI Brochure (`kg m s-2`, `km/h`, `W/(m2 K)`, `N·m`,
`m²`, `µs`), the units declared in `units` (a symbol, its size `value · π^pi` in another unit),
and base units declared in `bases` (a bit, a currency). Exponents follow the symbol (`m2`,
`s-1`, `s^-1`, `s⁻¹`); one `/` divides by what follows it. A term is `coefficient · π^pi ·
Π quantity^power` (power 1 by default), optionally standing for a physical `constant` (`value`,
`pi`, `unit`; 1 by default) and with a relative `tolerance` on the coefficient (0 by default).

## Main definitions

* `Cert.verifyUnitConsistencyJson`.

## Main statements

* In `Englib.Cert.Core.UnitCheck.Meaning`: `Cert.VerifiedUnitConsistency.physical`.

## Tags

certificate, JSON, units, dimensions, dimensional analysis, unit conversion, SI
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.UnitCheck

/-- A unit declared by the certificate: `1 symbol = value · π^pi unit`. -/
structure UcUnitLit where
  /-- The symbol. -/
  symbol : String
  /-- The rational part of its size in `unit`. -/
  value : RatLit
  /-- The power of `π` in its size (0 by default). -/
  pi : Option Int := none
  /-- The unit its size is given in. -/
  unit : String
  /-- For a scale that does not start at zero: where its 0 is, in `unit`. -/
  offset : Option RatLit := none
  deriving FromJson, ToJson

/-- A quantity of the program: a name and the unit its number is in. -/
structure UcQuantityLit where
  /-- The name. -/
  name : String
  /-- The unit. -/
  unit : String
  deriving FromJson, ToJson

/-- A factor of a term: a quantity to a power (1 by default). -/
structure UcFactorLit where
  /-- The quantity. -/
  quantity : String
  /-- The power. -/
  power : Option Int := none
  deriving FromJson, ToJson

/-- The physical constant a term stands for: `value · π^pi`, in `unit`. -/
structure UcConstantLit where
  /-- Its rational part. -/
  value : RatLit
  /-- The power of `π` (0 by default). -/
  pi : Option Int := none
  /-- Its unit (`1` by default). -/
  unit : Option String := none
  deriving FromJson, ToJson

/-- A term: `coefficient · π^pi · Π factors`. -/
structure UcTermLit where
  /-- The code's coefficient. -/
  coefficient : RatLit
  /-- The power of `π` in the coefficient (0 by default). -/
  pi : Option Int := none
  /-- The factors. -/
  factors : Option (Array UcFactorLit) := none
  /-- The physical constant the term stands for (1 by default). -/
  constant : Option UcConstantLit := none
  /-- The relative error allowed on the coefficient (0 by default). -/
  tolerance : Option RatLit := none
  deriving FromJson, ToJson

/-- An equation: `lhs = Σ terms`. -/
structure UcEquationLit where
  /-- A name (optional). -/
  name : Option String := none
  /-- The quantity on the left side. -/
  lhs : String
  /-- The terms. -/
  terms : Array UcTermLit
  deriving FromJson, ToJson

/-- A conversion of the code: `to = coefficient · π^pi · from + offset`. -/
structure UcConversionLit where
  /-- A name (optional). -/
  name : Option String := none
  /-- The quantity converted from. -/
  «from» : String
  /-- The quantity converted to. -/
  «to» : String
  /-- The code's coefficient. -/
  coefficient : RatLit
  /-- The power of `π` in the coefficient (0 by default). -/
  pi : Option Int := none
  /-- The code's added constant (0 by default). -/
  offset : Option RatLit := none
  /-- The relative error allowed on both (0 by default). -/
  tolerance : Option RatLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `unit-consistency` certificate. -/
structure UnitConsistencyLit where
  /-- Must be `"unit-consistency"`. -/
  kind : String
  /-- Further base units (optional). -/
  bases : Option (Array String) := none
  /-- Units declared by the certificate (optional). -/
  units : Option (Array UcUnitLit) := none
  /-- The quantities. -/
  quantities : Array UcQuantityLit
  /-- The equations. -/
  equations : Array UcEquationLit
  /-- Conversions between quantities (optional). -/
  conversions : Option (Array UcConversionLit) := none
  /-- A name for the program (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A unit as size and dimension. -/
abbrev UcUnit := Scale × Dims

/-- The digit of a superscript or ordinary digit character. -/
def ucDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else
  match c with
  | '⁰' => some 0 | '¹' => some 1 | '²' => some 2 | '³' => some 3 | '⁴' => some 4
  | '⁵' => some 5 | '⁶' => some 6 | '⁷' => some 7 | '⁸' => some 8 | '⁹' => some 9
  | _ => none

/-- A character that ends a symbol. -/
def ucStop (c : Char) : Bool :=
  (ucDigit c).isSome || c ∈ [' ', '·', '*', '.', '/', '(', ')', '^', '-', '−', '⁻']

/-- The product of two units. -/
def ucMul (a b : UcUnit) : UcUnit := (a.1.mul b.1, a.2.add b.2)

/-- A unit to an integer power. -/
def ucPow (a : UcUnit) (p : Int) : UcUnit := (a.1.zpow p, Dims.smul p a.2)

/-- Read an exponent (none: 1). -/
def ucExponent (cs : List Char) : Option Int × List Char :=
  let cs := match cs with
    | '^' :: r => r
    | r => r
  let (neg, cs) := match cs with
    | '-' :: r | '−' :: r | '⁻' :: r => (true, r)
    | r => (false, r)
  let digits := cs.takeWhile fun c => (ucDigit c).isSome
  let rest := cs.drop digits.length
  if digits.isEmpty then (none, rest) else
  let n := digits.foldl (fun acc c => acc * 10 + (ucDigit c).getD 0) 0
  (some (if neg then -(n : Int) else n), rest)

mutual
/-- Read a product of factors, up to `/`, `)` or the end. -/
partial def ucProduct (look : String → Except String UcUnit) (acc : UcUnit) :
    List Char → Except String (UcUnit × List Char)
  | [] => pure (acc, [])
  | c :: r =>
    if c ∈ [' ', '·', '*', '.'] then ucProduct look acc r
    else if c == '/' || c == ')' then pure (acc, c :: r)
    else do
      let (f, rest) ← ucFactor look (c :: r)
      ucProduct look (ucMul acc f) rest

/-- Read a factor: a symbol, `1`, or a parenthesised unit, then its exponent. -/
partial def ucFactor (look : String → Except String UcUnit) :
    List Char → Except String (UcUnit × List Char)
  | '(' :: r => do
    let (u, rest) ← ucExpr look r
    match rest with
    | ')' :: rest =>
      let (e, rest) := ucExponent rest
      pure (ucPow u (e.getD 1), rest)
    | _ => throw "a ')' is missing"
  | '1' :: r => pure ((.one, #[]), r)
  | cs => do
    let sym := cs.takeWhile fun c => !ucStop c
    if sym.isEmpty then throw s!"unexpected '{String.ofList (cs.take 1)}'"
    let u ← look (String.ofList sym)
    let (e, rest) := ucExponent (cs.drop sym.length)
    pure (ucPow u (e.getD 1), rest)

/-- Read a unit: a product, then at most one `/` and a product. -/
partial def ucExpr (look : String → Except String UcUnit) (cs : List Char) :
    Except String (UcUnit × List Char) := do
  let (num, rest) ← ucProduct look (.one, #[]) cs
  match rest with
  | '/' :: r =>
    let (den, rest) ← ucProduct look (.one, #[]) r
    if rest.head? == some '/' then throw "use one '/' only (or parentheses)"
    pure (ucMul num (ucPow den (-1)), rest)
  | _ => pure (num, rest)
end

/-- Read a whole unit. -/
def ucParse (look : String → Except String UcUnit) (s : String) : Except String UcUnit := do
  let (u, rest) ← ucExpr look s.toList
  unless rest.isEmpty do throw s!"unexpected '{String.ofList rest}'"
  return u

/-- A size as text: `18/5`, `π/180`, `1/30·π`. -/
def ucScaleText (a : Scale) : String :=
  let q := if a.q.den == 1 then toString a.q.num else s!"{a.q.num}/{a.q.den}"
  match a.e with
  | 0 => q
  | 1 => if a.q == 1 then "π" else s!"{q}·π"
  | e => if a.q == 1 then s!"π^{e}" else s!"{q}·π^{e}"

/-- A dimension as text, in base units: `m s-1`, `1`. -/
def ucDimsText (names : Array String) (d : Dims) : String :=
  let parts := (List.range d.size).filterMap fun i =>
    let e := d.getD i 0
    if e == 0 then none
    else some (if e == 1 then names.getD i "?" else s!"{names.getD i "?"}{e}")
  if parts.isEmpty then "1" else " ".intercalate parts

/-- A verified `unit-consistency` certificate. -/
structure VerifiedUnitConsistency where
  /-- The equations. -/
  eqs : List Equation
  /-- The conversions. -/
  convs : List Conversion
  /-- The number of units declared by the certificate. -/
  declared : Nat
  /-- **Proof**: every equation passes. -/
  ok : eqs.all Equation.ok = true
  /-- **Proof**: every conversion passes. -/
  convOk : convs.all Conversion.ok = true

/-- Why a scale that does not start at zero cannot be a factor. -/
def ucAffineText (s : String) : String :=
  s!"\"{s}\" does not start at zero (a Celsius temperature is not a multiple of the kelvin): \
    use it as a whole unit in a conversion, and write a difference of temperatures in K"

/-- Validate a raw `unit-consistency` certificate. -/
def verifyUnitConsistency (cert : UnitConsistencyLit) :
    Except String VerifiedUnitConsistency := do
  unless cert.kind = "unit-consistency" do
    throw s!"kind: expected \"unit-consistency\", got \"{cert.kind}\""
  let conversions := cert.conversions.getD #[]
  needSome "equations" "equation or conversion" (cert.equations.size + conversions.size)
  let bases := cert.bases.getD #[]
  let names := baseSymbols ++ bases
  let mut declared : Std.HashMap String UcUnit := {}
  for b in bases, j in [0:bases.size] do
    if (lookup b).isSome || declared.contains b then
      throw s!"bases[{j}]: \"{b}\" is already a unit"
    declared := declared.insert b (.one, (Array.replicate (7 + j) 0).push 1)
  let units := cert.units.getD #[]
  let mut affine : Std.HashMap String (UcUnit × Rat) := {}
  for (s, size, zero) in affineUnits do
    affine := affine.insert s ((⟨size, 0⟩, dims 0 0 0 0 1 0 0), zero)
  for u in units, j in [0:units.size] do
    let w := s!"units[{j}]"
    let d := declared
    let a := affine
    let look (s : String) : Except String UcUnit := match d[s]?, lookup s with
      | some x, _ => pure x
      | none, some x => pure x
      | none, none =>
        if a.contains s then throw (ucAffineText s) else throw s!"\"{s}\" is not a unit"
    let base ← match ucParse look u.unit with
      | .ok x => pure x
      | .error e => throw s!"{w}.unit: {e}"
    let v := u.value.toRat
    unless 0 < v do throw s!"{w}.value: a unit's size must be positive"
    let size := ucMul (⟨v, u.pi.getD 0⟩, #[]) base
    let zero ← match u.offset with
      | none => pure (0 : Rat)
      | some o =>
        unless base.1.e == 0 do throw s!"{w}.offset: the unit must have a rational size"
        pure (o.toRat * base.1.q)
    -- a symbol of the customary units or of the temperature scales may be declared again only
    -- with its exact value
    let known : Option (UcUnit × Rat) := match affine[u.symbol]? with
      | some x => some x
      | none => (customaryUnits.find? (·.1 == u.symbol)).map fun (_, s, dd) => ((s, dd), 0)
    match known with
    | some ((s, dd), z) =>
      unless s == size.1 && Dims.eq dd size.2 && z == zero do
        throw s!"{w}: \"{u.symbol}\" is in the catalogue with another value ({ucScaleText s} in SI)"
    | none =>
      if (lookup u.symbol).isSome || declared.contains u.symbol then
        throw s!"{w}: \"{u.symbol}\" is already a unit"
      if zero == 0 then declared := declared.insert u.symbol size
      else affine := affine.insert u.symbol (size, zero)
  let d := declared
  let a := affine
  let look (s : String) : Except String UcUnit := match d[s]?, lookup s with
    | some x, _ => pure x
    | none, some x => pure x
    | none, none =>
      if a.contains s then throw (ucAffineText s) else throw s!"\"{s}\" is not a unit"
  let mut qs : Std.HashMap String UcUnit := {}
  let mut zeros : Std.HashMap String Rat := {}
  for q in cert.quantities, j in [0:cert.quantities.size] do
    if qs.contains q.name then throw s!"quantities[{j}]: \"{q.name}\" is listed twice"
    match affine[q.unit]? with
    | some (u, z) =>
      qs := qs.insert q.name u
      zeros := zeros.insert q.name z
    | none => match ucParse look q.unit with
      | .ok u => qs := qs.insert q.name u
      | .error e => throw s!"quantities[{j}].unit: {e}"
  let quantity (w s : String) : Except String UcUnit := match qs[s]? with
    | some u => pure u
    | none => throw s!"{w}: \"{s}\" is not a quantity"
  let mut eqs : List Equation := []
  for e in cert.equations, i in [0:cert.equations.size] do
    let w := s!"equations[{i}]"
    let label := match e.name with
      | some n => s!"{w} ({n})"
      | none => w
    for n in #[e.lhs] ++ e.terms.flatMap fun t => (t.factors.getD #[]).map (·.quantity) do
      if zeros.contains n then
        throw s!"{label}: \"{n}\" is on a scale that does not start at zero: convert it first, \
          with a conversion"
    let (ls, ld) ← quantity s!"{w}.lhs" e.lhs
    let mut terms : List Term := []
    for t in e.terms, k in [0:e.terms.size] do
      let wt := s!"{label}, term {k}"
      let fs := t.factors.getD #[]
      let mut factors : List Factor := []
      for f in fs, m in [0:fs.size] do
        let (s, dd) ← quantity s!"{w}.terms[{k}].factors[{m}].quantity" f.quantity
        factors := factors ++ [⟨s, dd, f.power.getD 1⟩]
      let (ks, kd) ← match t.constant with
        | some c => do
          let (us, ud) ← match ucParse look (c.unit.getD "1") with
            | .ok x => pure x
            | .error err => throw s!"{w}.terms[{k}].constant.unit: {err}"
          pure ((Scale.mk c.value.toRat (c.pi.getD 0)).mul us, ud)
        | none => pure (Scale.one, (#[] : Dims))
      let term : Term := ⟨⟨t.coefficient.toRat, t.pi.getD 0⟩, ks, kd, factors,
        (t.tolerance.map RatLit.toRat).getD 0⟩
      let td := term.kd.add (sumDims term.factors)
      unless Dims.eq td ld do
        throw s!"{wt}: its dimension is {ucDimsText names td}, the left side's \
          {ucDimsText names ld}"
      unless close term.coef (term.target ls) term.tol do
        throw s!"{wt}: the coefficient is {ucScaleText term.coef}, the units require \
          {ucScaleText (term.target ls)}{if term.tol == 0 then "" else
            s!" (within {term.tol.num}/{term.tol.den})"}"
      terms := terms ++ [term]
    eqs := eqs ++ [⟨ls, ld, terms⟩]
  let mut convs : List Conversion := []
  for c in conversions, i in [0:conversions.size] do
    let w := match c.name with
      | some n => s!"conversions[{i}] ({n})"
      | none => s!"conversions[{i}]"
    let (sf, df) ← quantity s!"{w}.from" c.«from»
    let (st, dt) ← quantity s!"{w}.to" c.«to»
    let conv : Conversion :=
      { coef := ⟨c.coefficient.toRat, c.pi.getD 0⟩, offset := (c.offset.map RatLit.toRat).getD 0
        sf, st, of := zeros.getD c.«from» 0, ot := zeros.getD c.«to» 0, df, dt
        tol := (c.tolerance.map RatLit.toRat).getD 0 }
    unless Dims.eq df dt do
      throw s!"{w}: from {ucDimsText names df} to {ucDimsText names dt}: not the same dimension"
    unless conv.of == conv.ot || st.e == 0 do
      throw s!"{w}: a constant needs a unit of rational size to convert to"
    unless conv.ok do
      throw s!"{w}: the units require to = {ucScaleText (sf.mul st.inv)} · from + \
        {conv.shift.num}/{conv.shift.den}, the code has {ucScaleText conv.coef} · from + \
        {conv.offset.num}/{conv.offset.den}"
    convs := convs ++ [conv]
  if h : eqs.all Equation.ok = true then
    if hc : convs.all Conversion.ok = true then return ⟨eqs, convs, units.size, h, hc⟩
    else throw "the check failed"
  else throw "the check failed"

/-- `verifyUnitConsistency` of a certificate's JSON value. -/
def verifyUnitConsistencyOfJson (j : Json) : Except String VerifiedUnitConsistency := do
  verifyUnitConsistency (← fromJson? (α := UnitConsistencyLit) j)

/-- Parse a JSON string and `verifyUnitConsistency` it. -/
def verifyUnitConsistencyJson (s : String) : Except String VerifiedUnitConsistency := do
  verifyUnitConsistency (← fromJson? (α := UnitConsistencyLit) (← Json.parse s))

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreUnitCheck

open Englib.Run Englib.Cert

/-- Checks `unit-consistency` certificates. -/
def checkUnitConsistency : KindCheck := .json fun j => do
  let V ← verifyUnitConsistencyOfJson j
  let n := V.eqs.foldl (fun a q => a + q.terms.length) 0
  pure ("consistent",
    s!"  (dimensions agree and every coefficient is the one its units require; \
      {V.eqs.length} equations, {n} terms{if V.convs.isEmpty then "" else
        s!", {V.convs.length} conversions"}; ",
    ["the equations and units are those of the code: that they are is not checked"] ++
    (if V.declared == 0 then [] else
      ["the sizes of the units declared in the certificate are not checked"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "unit-consistency", check := checkUnitConsistency }]

end Englib.Cert.Kinds.CoreUnitCheck
