/-
Copyright (c) 2019 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Marc Huisinga
-/
-- Modified for Englib (2026) from Lean 4 v4.36.0: namespace `Englib.Run`, `Init` and `Std` only.
module

public import Init.Data.Range
public import Init.Data.OfScientific
public import Init.Data.Hashable
public import Std.Data.TreeMap.Raw.Basic
public import Init.Data.Ord.String
import Init.Data.Range.Polymorphic.Iterators
import Init.Data.Range.Polymorphic.Nat
import Init.Data.String.Substring
import Init.Data.ToString.Macro

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

namespace Englib.Run

/-- A decimal number represented as `mantissa * 10^-exponent`. -/
structure JsonNumber where
  /-- The digits, with their sign. -/
  mantissa : Int
  /-- The number of decimals: the value is `mantissa / 10 ^ exponent`. -/
  exponent : Nat
  deriving DecidableEq, Hashable

namespace JsonNumber

/-- A natural number, with no decimals. -/
@[expose] protected def fromNat (n : Nat) : JsonNumber := ⟨n, 0⟩
/-- An integer, with no decimals. -/
@[expose] protected def fromInt (n : Int) : JsonNumber := ⟨n, 0⟩

instance : Coe Nat JsonNumber := ⟨JsonNumber.fromNat⟩
instance : Coe Int JsonNumber := ⟨JsonNumber.fromInt⟩
instance : OfNat JsonNumber n := ⟨JsonNumber.fromNat n⟩

private partial def countDigits (n : Nat) : Nat :=
  let rec loop (n digits : Nat) : Nat :=
    if n ≤ 9 then
      digits
    else
      loop (n/10) (digits+1)
  loop n 1

/-- Represents `n = mantissa * 10^-exponent` as `(sign, mantissa', exponent')`,
where `sign ∈ {-1,0,1}` and `n = sign * 0.mantissa' * 10^exponent'`.

This is a normal form: if `m1 * 10^-e1 = m2 * 10^-e2`,
then `normalize ⟨m1, e1⟩ == normalize ⟨m2, e2⟩`. -/
protected def normalize : JsonNumber → Int × Nat × Int
  | ⟨m, e⟩ => Id.run do
    if m = 0 then (0, 0, 0)
    else
      let sign : Int := if m > 0 then 1 else -1
      let mut mAbs := m.natAbs
      let nDigits := countDigits mAbs
      -- eliminate trailing zeros
      for _ in *...nDigits do
        if mAbs % 10 = 0 then
          mAbs := mAbs / 10
        else
          break
      (sign, mAbs, -(e : Int) + nDigits)

-- todo (Dany): We should have an Ordering version of this.
/-- Whether `a < b`, comparing the values (not the representations). -/
def lt (a b : JsonNumber) : Bool :=
  let (as, am, ae) := a.normalize
  let (bs, bm, be) := b.normalize
  if as ≠ bs then as < bs
  else if as = 0 then false -- 0 ≮ 0
  else
    let ((am, ae), (bm, be)) :=
      if as = -1 then
        ((bm, be), (am, ae))
      else
        ((am, ae), (bm, be))
    if ae < be then true
    else if ae > be then false
    else
      let amDigits := countDigits am
      let bmDigits := countDigits bm
      -- align the mantissas
      let (am, bm) :=
        if amDigits < bmDigits then
          (am * 10^(bmDigits - amDigits), bm)
        else
          (am, bm * 10^(amDigits - bmDigits))
      am < bm

instance ltProp : LT JsonNumber :=
  ⟨fun a b => lt a b = true⟩

instance (a b : JsonNumber) : Decidable (a < b) :=
  inferInstanceAs (Decidable (lt a b = true))

instance : Ord JsonNumber where
  compare x y :=
    if x < y then Ordering.lt
    else if x > y then Ordering.gt
    else Ordering.eq

/-- The number in decimal notation, or in scientific notation when it is very large or very small,
as Lean writes it. -/
protected def toString : JsonNumber → String
  | ⟨m, 0⟩ => m.repr
  | ⟨m, e⟩ =>
    let sign := if m ≥ 0 then "" else "-"
    let m := m.natAbs
    -- if there are too many zeroes after the decimal, we
    -- use exponents to compress the representation.
    -- this is mostly done for memory usage reasons:
    -- the size of the representation would otherwise
    -- grow exponentially in the value of exponent.
    let exp : Int := 9 + countDigits m - (e : Int)
    let exp := if exp < 0 then exp else 0
    let e' := 10 ^ (e - exp.natAbs)
    let left := (m / e').repr
    if m % e' = 0 && exp = 0 then
      s!"{sign}{left}"
    else
      let right := e' + m % e'
        |>.repr.toRawSubstring.drop 1
        |>.dropRightWhile (fun c => c = '0')
        |>.toString
      let exp := if exp = 0 then "" else "e" ++ exp.repr
      s!"{sign}{left}.{right}{exp}"

/-- `shiftl n s` shifts `n` by `s` places to the left, i.e., multiplies it by `10^s`. -/
protected def shiftl : JsonNumber → Nat → JsonNumber
  -- if s ≤ e, then 10 ^ (s - e) = 1, and hence the mantissa remains unchanged.
  -- otherwise, the expression pads the mantissa with zeroes
  -- to accommodate for the remaining places to shift.
  | ⟨m, e⟩, s => ⟨m * (10 ^ (s - e) : Nat), e - s⟩

/-- `shiftr n s` shifts `n` by `s` places to the right, i.e., divides it by `10^s`. -/
protected def shiftr : JsonNumber → Nat → JsonNumber
  | ⟨m, e⟩, s => ⟨m, e + s⟩

instance : ToString JsonNumber := ⟨JsonNumber.toString⟩

instance : Repr JsonNumber where
  reprPrec | ⟨m, e⟩, _ => Std.Format.bracket "⟨" (repr m ++ "," ++ repr e) "⟩"

instance : OfScientific JsonNumber where
  ofScientific mantissa exponentSign decimalExponent :=
    if exponentSign then
      {mantissa := mantissa, exponent := decimalExponent}
    else
      {mantissa := (mantissa * 10 ^ decimalExponent : Nat), exponent := 0}

instance : Neg JsonNumber where
  neg jn := ⟨- jn.mantissa, jn.exponent⟩

instance : Inhabited JsonNumber := ⟨0⟩

/-- The nearest floating-point number. -/
def toFloat : JsonNumber → Float
  | ⟨m, e⟩ => (if m >= 0 then 1.0 else -1.0) * OfScientific.ofScientific m.natAbs true e

/-- Creates a json number from a positive float, panicking if it isn't.
[todo]EdAyers: Currently goes via a string representation, when more float primitives are available
should switch to using those. -/
private def fromPositiveFloat! (x : Float) : JsonNumber :=
  match Lean.Syntax.decodeScientificLitVal? (toString x) with
  | none => panic! s!"Failed to parse {toString x}"
  | some (m, sign, e) => OfScientific.ofScientific m sign e

/-- Attempts to convert a float to a JsonNumber, if the number isn't finite returns
the appropriate string from "NaN", "Infinity", "-Infinity". -/
def fromFloat? (x : Float): Sum String JsonNumber :=
  if x.isNaN then Sum.inl "NaN"
  else if x.isInf then
    Sum.inl <| if x > 0 then "Infinity" else "-Infinity"
  else if x == 0.0 then
    Sum.inr 0 -- special case to avoid -0.0
  else if x < 0.0 then
    Sum.inr <| Neg.neg <| fromPositiveFloat! <| Neg.neg <| x
  else
    Sum.inr <| fromPositiveFloat! <| x

end JsonNumber

/-- String order, as a `Bool`. -/
def strLt (a b : String) := Decidable.decide (a < b)

/-- A numeric array kept in its binary form (an array in a file beside a certificate, read by
`Cert.Arrays`), whose elements are read one at a time: the lengths of its remaining axes, their
strides in elements, the position of its first element, and the exact value `(num, den)` of the
element at a position (`den` positive, the fraction in lowest terms). As JSON it is the nested
array of its elements, an integer as a number and any other value as the string `"num/den"`
(`Json.force`): the value the array would have if written in the certificate. -/
structure Blob where
  /-- The lengths of the axes (empty: one number). -/
  shape : List Nat
  /-- The stride of each axis, in elements. -/
  strides : List Nat
  /-- The position of the first element. -/
  base : Nat
  /-- The exact value of the element at a position. -/
  get : Nat → Int × Nat

instance : Inhabited Blob := ⟨⟨[], [], 0, fun _ => (0, 1)⟩⟩

namespace Blob

/-- The number of elements along the first axis (`0` for a single number). -/
def length (b : Blob) : Nat := b.shape.headD 0

/-- The subarray at position `i` of the first axis. -/
def sub (b : Blob) (i : Nat) : Blob :=
  { b with shape := b.shape.tail, strides := b.strides.tail,
           base := b.base + i * b.strides.headD 0 }

/-- The value of a single number (no axes left). -/
def value? (b : Blob) : Option (Int × Nat) :=
  if b.shape.isEmpty then some (b.get b.base) else none

end Blob

/-- A [JSON](https://www.json.org/json-en.html) value; `blob` is a numeric array kept in its
binary form, which reads as the nested array of its elements (`Json.force`). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | arr (elems : Array Json)
  | obj (kvPairs : Std.TreeMap.Raw String Json)
  | blob (b : Blob)
  deriving Inhabited

namespace Json

/-- The JSON value of an exact fraction `(num, den)`: a number if `den = 1`, else the string
`"num/den"`. -/
def ofFraction (v : Int × Nat) : Json :=
  if v.2 == 1 then num ⟨v.1, 0⟩ else str s!"{v.1}/{v.2}"

/-- A `blob` as the JSON it stands for, one level: a number, or the array of its subarrays
(each still a `blob`); any other value unchanged. -/
def force : Json → Json
  | blob b => match b.value? with
    | some v => ofFraction v
    | none => arr ((Array.range b.length).map fun i => blob (b.sub i))
  | j => j

private partial def beq' : Json → Json → Bool
  | blob a, j      => beq' (blob a).force j
  | j,      blob b => beq' j (blob b).force
  | null,   null   => true
  | bool a, bool b => a == b
  | num a,  num b  => a == b
  | str a,  str b  => a == b
  | arr a,  arr b  =>
    let _ : BEq Json := ⟨beq'⟩
    a == b
  | obj a,  obj b =>
    let _ : BEq Json := ⟨beq'⟩
    let szA := a.foldl (init := 0) (fun a _ _ => a + 1)
    let szB := b.foldl (init := 0) (fun a _ _ => a + 1)
    szA == szB && a.all fun field fa =>
      match b.get? field with
      | none    => false
      | some fb => fa == fb
  | _,      _      => false

instance : BEq Json where
  beq := private beq'

private partial def hash' : Json → UInt64
  | blob b => hash' (blob b).force
  | null   => 11
  | bool b => mixHash 13 <| hash b
  | num n  => mixHash 17 <| hash n
  | str s  => mixHash 19 <| hash s
  | arr elems =>
    mixHash 23 <| elems.foldl (init := 7) fun r a => mixHash r (hash' a)
  | obj kvPairs =>
    mixHash 29 <| kvPairs.foldl (init := 7) fun r k v => mixHash r <| mixHash (hash k) (hash' v)

instance : Hashable Json where
  hash := private hash'

/-- The object with these fields (a later duplicate replaces an earlier one). -/
def mkObj (o : List (String × Json)) : Json :=
  obj <| Std.TreeMap.Raw.ofList o

instance : Coe Nat Json := ⟨fun n => Json.num n⟩
instance : Coe Int Json := ⟨fun n => Json.num n⟩
instance : Coe String Json := ⟨Json.str⟩
instance : Coe Bool Json := ⟨Json.bool⟩
instance : OfNat Json n := ⟨Json.num n⟩

/-- Whether the value is `null`. -/
def isNull : Json -> Bool
  | null => true
  | _    => false

/-- The fields of an object; fails with "object expected" on anything else. -/
def getObj? : Json → Except String (Std.TreeMap.Raw String Json compare)
  | obj kvs => return kvs
  | _       => throw "object expected"

/-- The elements of an array; fails with "array expected" on anything else. -/
def getArr? (j : Json) : Except String (Array Json) :=
  match j.force with
  | arr a => return a
  | _     => throw "array expected"

/-- A string; fails with "String expected" on anything else. -/
def getStr? (j : Json) : Except String String :=
  match j.force with
  | str s => return s
  | _     => throw "String expected"

/-- A natural number written without decimals or exponent that leaves decimals; fails with "Natural
number expected" on anything else. -/
def getNat? (j : Json) : Except String Nat :=
  match j.force with
  | (n : Nat) => return n
  | _         => throw "Natural number expected"

/-- An integer written without decimals or exponent that leaves decimals; fails with "Integer
expected" on anything else. -/
def getInt? (j : Json) : Except String Int :=
  match j.force with
  | (i : Int) => return i
  | _         => throw "Integer expected"

/-- A Boolean; fails with "Bool expected" on anything else. -/
def getBool? : Json → Except String Bool
  | (b : Bool) => return b
  | _          => throw "Bool expected"

/-- A number; fails with "number expected" on anything else. -/
def getNum? (j : Json) : Except String JsonNumber :=
  match j.force with
  | num n => return n
  | _     => throw "number expected"

/-- The field `k` of an object; fails when it is missing or the value is not an object. -/
def getObjVal? : Json → String → Except String Json
  | obj kvs, k =>
    match kvs.get? k with
    | some v => return v
    | none => throw s!"property not found: {k}"
  | _      , _ => throw "object expected"

/-- The field `k` of an object, or `null` when it is missing or the value is not an object. -/
def getObjValD (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD null

/-- Assuming both inputs `o₁, o₂` are json objects, will compute `{...o₁, ...o₂}`.
If `o₁` is not a json object, `o₂` will be returned.
-/
def mergeObj : Json → Json → Json
  | obj kvs₁, obj kvs₂ =>
    obj <| kvs₂.foldl Std.TreeMap.Raw.insert kvs₁
  | _, j₂ => j₂

end Json
end Englib.Run
