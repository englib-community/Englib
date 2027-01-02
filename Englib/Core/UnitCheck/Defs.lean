/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Units of measurement in equations: definitions

The definitions of `Englib.Core.UnitCheck` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace UnitCheck

/-- An exact number `q · πᵉ`: the size of a unit in coherent SI units (the degree is `π/180`
radian), or a coefficient. -/
structure Scale where
  /-- The rational part. -/
  q : Rat
  /-- The power of `π`. -/
  e : Int
  deriving BEq, Inhabited

namespace Scale

/-- The number 1. -/
def one : Scale := ⟨1, 0⟩

/-- The product. -/
def mul (a b : Scale) : Scale := ⟨a.q * b.q, a.e + b.e⟩

/-- The inverse. -/
def inv (a : Scale) : Scale := ⟨a.q⁻¹, -a.e⟩

/-- The power `aᵖ`, `p` an integer. -/
def zpow (a : Scale) (p : Int) : Scale :=
  if 0 ≤ p then ⟨a.q ^ p.toNat, a.e * p⟩ else ⟨(a.q ^ p.natAbs)⁻¹, a.e * p⟩

end Scale

/-- A dimension: the exponents of the base units, in order (the seven SI base units first, then
any others declared); missing places are 0. -/
abbrev Dims := Array Int

/-- The sum of two dimensions (the dimension of a product). -/
def Dims.add (a b : Dims) : Dims :=
  (Array.range (Max.max a.size b.size)).map fun i => a.getD i 0 + b.getD i 0

/-- `p` times a dimension (the dimension of a power). -/
def Dims.smul (p : Int) (a : Dims) : Dims := a.map (p * ·)

/-- Two dimensions are equal (missing places are 0). -/
def Dims.eq (a b : Dims) : Bool :=
  (List.range (Max.max a.size b.size)).all fun i => a.getD i 0 == b.getD i 0

/-- A factor of a term: a quantity's unit (size and dimension) raised to the power `p`. -/
structure Factor where
  /-- The size of the quantity's unit. -/
  s : Scale
  /-- The dimension of the quantity's unit. -/
  d : Dims
  /-- The power. -/
  p : Int

/-- A term `c · Π xᵢ^pᵢ` of an equation as code computes it, with the numbers `xᵢ` in their
units: `coef` is the code's coefficient `c`, and `k` (dimension `kd`) the physical constant the
term stands for, its value times the size of its unit (1 for a pure conversion), so that the
physical term is `k · Π Xᵢ^pᵢ`. `tol` is the relative error allowed on `c` (0: exact). -/
structure Term where
  /-- The code's coefficient. -/
  coef : Scale
  /-- The physical constant, in coherent SI units. -/
  k : Scale
  /-- The dimension of the physical constant. -/
  kd : Dims
  /-- The factors. -/
  factors : List Factor
  /-- The relative error allowed on the coefficient. -/
  tol : Rat

/-- The product of the sizes of the factors, each to its power. -/
def prodScale : List Factor → Scale
  | [] => .one
  | f :: fs => (f.s.zpow f.p).mul (prodScale fs)

/-- The sum of the dimensions of the factors, each times its power. -/
def sumDims : List Factor → Dims
  | [] => #[]
  | f :: fs => (Dims.smul f.p f.d).add (sumDims fs)

/-- The coefficient the units require: `k · Π sᵢ^pᵢ / s_lhs`. -/
def Term.target (t : Term) (lhs : Scale) : Scale := (t.k.mul (prodScale t.factors)).mul lhs.inv

/-- `|x|` on rationals. -/
def ratAbs (x : Rat) : Rat := if x < 0 then -x else x

/-- A lower bound of `π`, `3.141 592 653 589 793 238 46` (20 decimals; proved in
`Englib.Core.UnitCheck`). -/
@[macro_inline] def piLo : Rat := 314159265358979323846 / 10 ^ 20

/-- An upper bound of `π`, `3.141 592 653 589 793 238 47`. -/
@[macro_inline] def piHi : Rat := 314159265358979323847 / 10 ^ 20

/-- Bounds of `πᵉ`. -/
def piPow (e : Int) : Rat × Rat :=
  if 0 ≤ e then (piLo ^ e.toNat, piHi ^ e.toNat) else ((piHi ^ e.natAbs)⁻¹, (piLo ^ e.natAbs)⁻¹)

/-- The coefficient `c` is within the relative error `tol` of `t`. With the same power of `π`,
exactly; for a coefficient without `π` and a `t` with, through bounds of `πᵉ`. -/
def close (c t : Scale) (tol : Rat) : Bool :=
  if c.e == t.e then decide (ratAbs (c.q - t.q) ≤ tol * ratAbs t.q)
  else if c.e == 0 then
    let a := t.q * (piPow t.e).1
    let b := t.q * (piPow t.e).2
    t.q != 0 && decide (Max.max (ratAbs (c.q - a)) (ratAbs (c.q - b)) ≤
      tol * Min.min (ratAbs a) (ratAbs b))
  else false

/-- A term is right for an equation whose left side has the unit of size `s` and dimension `d`:
the dimensions agree and the coefficient is the one the units require. -/
def Term.ok (t : Term) (s : Scale) (d : Dims) : Bool :=
  Dims.eq (t.kd.add (sumDims t.factors)) d && close t.coef (t.target s) t.tol

/-- An equation of the code: its left side's unit (size `s`, dimension `d`) and its terms. -/
structure Equation where
  /-- The size of the left side's unit. -/
  s : Scale
  /-- The dimension of the left side's unit. -/
  d : Dims
  /-- The terms. -/
  terms : List Term

/-- Every term of the equation passes, and the left side's unit has a size other than 0. -/
def Equation.ok (q : Equation) : Bool := q.s.q != 0 && q.terms.all (·.ok q.s q.d)

/-- A conversion the code makes: `to = coef · from + offset`, between the numbers of two
quantities. The number `x` of a quantity stands for `x · s + o` in coherent SI units (`o` is 0
except for a temperature scale or a gauge). -/
structure Conversion where
  /-- The code's coefficient. -/
  coef : Scale
  /-- The code's added constant. -/
  offset : Rat
  /-- The size of the unit converted from. -/
  sf : Scale
  /-- The size of the unit converted to. -/
  st : Scale
  /-- Where the unit converted from has its zero, in SI. -/
  of : Rat
  /-- Where the unit converted to has its zero, in SI. -/
  ot : Rat
  /-- The dimension of the first. -/
  df : Dims
  /-- The dimension of the second. -/
  dt : Dims
  /-- The relative error allowed on the coefficient and the constant. -/
  tol : Rat

/-- The constant the units require. -/
def Conversion.shift (c : Conversion) : Rat := (c.of - c.ot) / c.st.q

/-- A conversion is right: same dimension, the coefficient and the constant the units require.
With a constant, the size of the unit converted to must be rational. -/
def Conversion.ok (c : Conversion) : Bool :=
  Dims.eq c.df c.dt && c.st.q != 0 && (c.of == c.ot || c.st.e == 0) &&
    close c.coef (c.sf.mul c.st.inv) c.tol &&
    decide (ratAbs (c.offset - c.shift) ≤ c.tol * ratAbs c.shift)

/-! ### The SI units

From BIPM, *The International System of Units (SI)*, 9th edition (2019), version 4.01 (June
2026), <https://doi.org/10.59161/AUEZ1291>, licence CC BY 4.0: Table 2 (§2.3.1, p. 127), Table 4
(§2.3.4, pp. 134–135), Table 7 (§3, p. 139) and Table 8 (§4, p. 141). -/

/-- The SI base units, in the order of Table 2: second, metre, kilogram, ampere, kelvin, mole,
candela. -/
def baseSymbols : Array String := #["s", "m", "kg", "A", "K", "mol", "cd"]

/-- The dimension `s^a m^b kg^c A^d K^e mol^f cd^g`. -/
def dims (s m kg a k mol cd : Int) : Dims := #[s, m, kg, a, k, mol, cd]

/-- The coherent SI units, with their dimension in base units: Table 2, and Table 4 without the
degree Celsius (a Celsius temperature is not a multiple of the kelvin: `t/°C = T/K − 273.15`,
§2.3.1, p. 131). The radian and the steradian are the unit one (Table 4, notes b and c); the
lumen is `cd sr` and the lux `cd sr m⁻²`. The gram is `10⁻³ kg`, so that prefixes apply to it. -/
@[macro_inline] def siUnits : List (String × Dims) := [
  ("s", dims 1 0 0 0 0 0 0), ("m", dims 0 1 0 0 0 0 0), ("kg", dims 0 0 1 0 0 0 0),
  ("A", dims 0 0 0 1 0 0 0), ("K", dims 0 0 0 0 1 0 0), ("mol", dims 0 0 0 0 0 1 0),
  ("cd", dims 0 0 0 0 0 0 1),
  ("rad", dims 0 0 0 0 0 0 0), ("sr", dims 0 0 0 0 0 0 0), ("Hz", dims (-1) 0 0 0 0 0 0),
  ("N", dims (-2) 1 1 0 0 0 0), ("Pa", dims (-2) (-1) 1 0 0 0 0), ("J", dims (-2) 2 1 0 0 0 0),
  ("W", dims (-3) 2 1 0 0 0 0), ("C", dims 1 0 0 1 0 0 0), ("V", dims (-3) 2 1 (-1) 0 0 0),
  ("F", dims 4 (-2) (-1) 2 0 0 0), ("Ω", dims (-3) 2 1 (-2) 0 0 0),
  ("S", dims 3 (-2) (-1) 2 0 0 0), ("Wb", dims (-2) 2 1 (-1) 0 0 0),
  ("T", dims (-2) 0 1 (-1) 0 0 0), ("H", dims (-2) 2 1 (-2) 0 0 0),
  ("lm", dims 0 0 0 0 0 0 1), ("lx", dims 0 (-2) 0 0 0 0 1), ("Bq", dims (-1) 0 0 0 0 0 0),
  ("Gy", dims (-2) 2 0 0 0 0 0), ("Sv", dims (-2) 2 0 0 0 0 0), ("kat", dims (-1) 0 0 0 0 1 0)]

/-- The SI prefixes of Table 7: symbol and power of ten (both `µ`, the micro sign, and `μ`, the
Greek letter, for micro). -/
@[macro_inline] def prefixes : List (String × Int) := [
  ("Q", 30), ("R", 27), ("Y", 24), ("Z", 21), ("E", 18), ("P", 15), ("T", 12), ("G", 9),
  ("M", 6), ("k", 3), ("h", 2), ("da", 1), ("d", -1), ("c", -2), ("m", -3), ("µ", -6),
  ("μ", -6), ("n", -9), ("p", -12), ("f", -15), ("a", -18), ("z", -21), ("y", -24),
  ("r", -27), ("q", -30)]

/-- The non-SI units of Table 8 whose value is exact and which have a symbol: minute, hour, day,
degree, minute and second of arc, are, hectare, barn, litre (`l` and `L`), tonne, angstrom,
gal, bar, astronomical unit, electronvolt, var. Not included: the dalton (its value has an
uncertainty), the nautical mile and the knot (no symbol), and the neper, bel and decibel
(logarithmic). -/
@[macro_inline] def otherUnits : List (String × Scale × Dims) := [
  ("min", ⟨60, 0⟩, dims 1 0 0 0 0 0 0), ("h", ⟨3600, 0⟩, dims 1 0 0 0 0 0 0),
  ("d", ⟨86400, 0⟩, dims 1 0 0 0 0 0 0),
  ("°", ⟨1 / 180, 1⟩, #[]), ("′", ⟨1 / 10800, 1⟩, #[]), ("″", ⟨1 / 648000, 1⟩, #[]),
  ("a", ⟨100, 0⟩, dims 0 2 0 0 0 0 0), ("ha", ⟨10000, 0⟩, dims 0 2 0 0 0 0 0),
  ("b", ⟨1 / 10 ^ 28, 0⟩, dims 0 2 0 0 0 0 0),
  ("l", ⟨1 / 1000, 0⟩, dims 0 3 0 0 0 0 0), ("L", ⟨1 / 1000, 0⟩, dims 0 3 0 0 0 0 0),
  ("t", ⟨1000, 0⟩, dims 0 0 1 0 0 0 0), ("Å", ⟨1 / 10 ^ 10, 0⟩, dims 0 1 0 0 0 0 0),
  ("Gal", ⟨1 / 100, 0⟩, dims (-2) 1 0 0 0 0 0), ("bar", ⟨100000, 0⟩, dims (-2) (-1) 1 0 0 0 0),
  ("au", ⟨149597870700, 0⟩, dims 0 1 0 0 0 0 0),
  ("eV", ⟨1602176634 / 10 ^ 28, 0⟩, dims (-2) 2 1 0 0 0 0),
  ("var", ⟨1, 0⟩, dims (-3) 2 1 0 0 0 0)]

/-- US customary units and the sea units, with their exact sizes: NIST Special Publication 811
(2008 edition), Appendix B (<https://doi.org/10.6028/NIST.SP.811e2008>): the international inch,
foot, yard and mile, the nautical mile and the knot, the avoirdupois pound (a mass) and ounce,
the pound-force, the pound-force per square inch, the horsepower of `550 ft lbf/s`, the US liquid
gallon of 231 cubic inches (`galUS`: the imperial gallon differs and is not in the catalogue) and
the degree Rankine. The US survey foot is not here either. -/
@[macro_inline] def customaryUnits : List (String × Scale × Dims) := [
  ("in", ⟨127 / 5000, 0⟩, dims 0 1 0 0 0 0 0), ("ft", ⟨381 / 1250, 0⟩, dims 0 1 0 0 0 0 0),
  ("yd", ⟨1143 / 1250, 0⟩, dims 0 1 0 0 0 0 0), ("mi", ⟨201168 / 125, 0⟩, dims 0 1 0 0 0 0 0),
  ("nmi", ⟨1852, 0⟩, dims 0 1 0 0 0 0 0), ("knot", ⟨463 / 900, 0⟩, dims (-1) 1 0 0 0 0 0),
  ("lb", ⟨45359237 / 10 ^ 8, 0⟩, dims 0 0 1 0 0 0 0),
  ("oz", ⟨45359237 / (16 * 10 ^ 8), 0⟩, dims 0 0 1 0 0 0 0),
  ("lbf", ⟨44482216152605 / 10 ^ 13, 0⟩, dims (-2) 1 1 0 0 0 0),
  ("psi", ⟨44482216152605 / 10 ^ 13 / (127 / 5000) ^ 2, 0⟩, dims (-2) (-1) 1 0 0 0 0),
  ("hp", ⟨550 * (381 / 1250) * (44482216152605 / 10 ^ 13), 0⟩, dims (-3) 2 1 0 0 0 0),
  ("galUS", ⟨231 * (127 / 5000) ^ 3, 0⟩, dims 0 3 0 0 0 0 0),
  ("°R", ⟨5 / 9, 0⟩, dims 0 0 0 0 1 0 0), ("degR", ⟨5 / 9, 0⟩, dims 0 0 0 0 1 0 0)]

/-- The temperature scales that do not start at absolute zero: symbol, size of a degree in kelvin
and the kelvin at 0 degrees. `t/°C = T/K − 273.15` (SI Brochure, §2.3.1) and
`T/K = (t/°F + 459.67)/1.8` (NIST SP 811, Appendix B). -/
@[macro_inline] def affineUnits : List (String × Rat × Rat) := [
  ("°C", 1, 5463 / 20), ("degC", 1, 5463 / 20),
  ("°F", 5 / 9, 45967 / 180), ("degF", 5 / 9, 45967 / 180)]

/-- A unit symbol of the catalogue: an SI unit or a unit of Table 8 as written, or a prefix of
Table 7 followed by an SI unit (or `g`; not `kg`, Table 7 forbids two prefixes); or a unit of
`customaryUnits`. -/
def lookup (sym : String) : Option (Scale × Dims) :=
  match siUnits.find? (·.1 == sym) with
  | some (_, d) => some (.one, d)
  | none => match (otherUnits ++ customaryUnits).find? (·.1 == sym) with
    | some (_, s, d) => some (s, d)
    | none =>
      let withPrefix := prefixes.filterMap fun (p, n) =>
        if sym.startsWith p then
          let rest := (sym.drop p.length).toString
          let pow : Scale := ⟨if 0 ≤ n then (10 : Rat) ^ n.toNat else 1 / (10 : Rat) ^ n.natAbs, 0⟩
          if rest == "g" then some (pow.mul ⟨1 / 1000, 0⟩, dims 0 0 1 0 0 0 0)
          else if rest == "kg" || rest.isEmpty then none
          else (siUnits.find? (·.1 == rest)).map fun (_, d) => (pow, d)
        else none
      match withPrefix with
      | [r] => some r
      | _ => if sym == "g" then some (⟨1 / 1000, 0⟩, dims 0 0 1 0 0 0 0) else none

end UnitCheck

end Englib
