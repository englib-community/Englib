/-
Copyright (c) 2019 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Marc Huisinga
-/
-- Modified for Englib (2026) from Lean 4 v4.37.1: namespace `Englib.Run`, `Init` and `Std` only.
module

public import Englib.Run.Json.Basic
public import Englib.Run.Json.Scan
public import Std.Internal.Parsec

set_option autoImplicit true
set_option relaxedAutoImplicit true

public section

open Std.Internal.Parsec
open Std.Internal.Parsec.String

namespace Englib.Run.Json.Parser

open Scan (byteAt)

/-- One hexadecimal digit. -/
def hexChar : Parser UInt16 := do
  let c ← any
  if '0' <= c && c <= '9' then
    pure $ (c.val - '0'.val).toUInt16
  else if 'a' <= c && c <= 'f' then
    pure $ (c.val - 'a'.val + 10).toUInt16
  else if 'A' <= c && c <= 'F' then
    pure $ (c.val - 'A'.val + 10).toUInt16
  else
    fail "invalid hex character"

/-- The second half of a UTF-16 surrogate pair (`\\uDC00` to `\\uDFFF`) after `low`, as one
character. -/
def finishSurrogatePair (low : UInt16) : Parser Char := do
  let c ← any
  if c != '\\' then fail ""
  let c ← any
  if c != 'u' then fail ""
  let c ← any
  if c != 'd' && c != 'D' then fail ""
  let u2 ← hexChar; let u3 ← hexChar; let u4 ← hexChar
  let val := (u2 <<< 8) ||| (u3 <<< 4) ||| u4
  if val < 0xC00 then fail "" -- low or not a surrogate
  let charVal := (((low.toUInt32 &&& 0x3FF) <<< 10) ||| (val.toUInt32 &&& 0x3FF)) + 0x10000
  if h : charVal.isValidChar then
    return ⟨charVal, h⟩
  else
    fail "" -- should be unreachable

/-- The character of an escape sequence, after its backslash. -/
def escapedChar : Parser Char := do
  let c ← any
  match c with
  | '\\' => return '\\'
  | '"'  => return '"'
  | '/'  => return '/'
  | 'b'  => return '\x08'
  | 'f'  => return '\x0c'
  | 'n'  => return '\n'
  | 'r'  => return '\x0d'
  | 't'  => return '\t'
  | 'u'  =>
    let u1 ← hexChar; let u2 ← hexChar; let u3 ← hexChar; let u4 ← hexChar
    let val := (u1 <<< 12) ||| (u2 <<< 8) ||| (u3 <<< 4) ||| u4
    if h : val < 0xD800 then
      return ⟨val.toUInt32, Or.inl h⟩
    else if h' : val < 0xE000 then
      -- low or high surrogate
      if val < 0xDC00 then
        -- low surrogate
        attempt (finishSurrogatePair val) <|> pure '\ufffd'
      else
        -- high/lone surrogate
        return '\ufffd' -- replacement character
    else
      return ⟨val.toUInt32,
        Or.inr ⟨Nat.not_lt.mp h', Nat.lt_trans val.toFin.isLt (by decide)⟩⟩
  | _ => fail "illegal \\u escape"

/-- The rest of a string, up to its closing quote, appended to `acc`. -/
partial def strCore (acc : String) : Parser String := do
  let c ← peek!
  if c == '"' then
    skip
    return acc
  else
    let c ← any
    if c == '\\' then
      strCore (acc.push (← escapedChar))
    -- as to whether c.val > 0xffff should be split up and encoded with multiple \u,
    -- the JSON standard is not definite: both directly printing the character
    -- and encoding it with multiple \u is allowed. we choose the former.
    else if 0x0020 <= c.val && c.val <= 0x10ffff then
      strCore (acc.push c)
    else
      fail "unexpected character in string"

/-- A string, after its opening quote. -/
@[inline] def str : Parser String := strCore ""

/-- The digits that follow, as a natural number appended to `acc`. -/
partial def natCore (acc : Nat) : Parser Nat := do
  if ← isEof then
    return acc
  else
    let c ← peek!
    if '0' <= c && c <= '9' then
      skip
      let acc' := 10*acc + (c.val - '0'.val).toNat
      natCore acc'
    else
      return acc

/-- The digits that follow, as a natural number appended to `acc`, with how many there are. -/
partial def natCoreNumDigits (acc digits : Nat) : Parser (Nat × Nat) := do
  if ← isEof then
    return (acc, digits)
  else
    let c ← peek!
    if '0' <= c && c <= '9' then
      skip
      let acc' := 10*acc + (c.val - '0'.val).toNat
      natCoreNumDigits acc' (digits+1)
    else
      return (acc, digits)

/-- Fails with "expected `desc`" unless the next character satisfies `p`; consumes nothing. -/
@[inline]
def lookahead (p : Char → Prop) (desc : String) [DecidablePred p] : Parser Unit := do
  let c ← peek!
  if p c then
    return ()
  else
    fail <| "expected " ++ desc

/-- A natural number whose first digit is not 0. -/
@[inline]
def natNonZero : Parser Nat := do
  lookahead (fun c => '1' <= c && c <= '9') "1-9"
  natCore 0

/-- At least one digit, as a natural number with the number of digits. -/
@[inline]
def natNumDigits : Parser (Nat × Nat) := do
  lookahead (fun c => '0' <= c && c <= '9') "digit"
  natCoreNumDigits 0 0

/-- At least one digit, as a natural number. -/
@[inline]
def natMaybeZero : Parser Nat := do
  lookahead (fun c => '0' <= c && c <= '9') "0-9"
  natCore 0

/-- An optional minus sign, as `-1` or `1`. -/
@[inline]
def numSign : Parser Int := do
  let c ← peek!
  if c == '-' then
    skip
    return (-1 : Int)
  else
    return 1

/-- The integer part of a number: `0`, or digits not starting with 0. -/
@[inline]
def nat : Parser Nat := do
  let c ← peek!
  if c == '0' then
    skip
    return 0
  else
    natNonZero

/-- A number without its exponent. -/
@[inline]
def numWithDecimals : Parser JsonNumber := do
  let sign ← numSign
  let whole ← nat
  if ← isEof then
    pure <| JsonNumber.fromInt (sign * whole)
  else
    let c ← peek!
    if c == '.' then
      skip
      let (n, d) ← natNumDigits
      if d > USize.size then fail "too many decimals"
      let mantissa' := sign * (whole * (10^d : Nat) + n)
      let exponent' := d
      pure <| JsonNumber.mk mantissa' exponent'
    else
      pure <| JsonNumber.fromInt (sign * whole)

/-- The exponent of a number, if any, applied to `value`; a positive exponent above 100000 is
refused. -/
@[inline]
def exponent (value : JsonNumber) : Parser JsonNumber := do
  if ← isEof then
    return value
  else
    let c ← peek!
    if c == 'e' || c == 'E' then
      skip
      let c ← peek!
      if c == '-' then
        skip
        let n ← natMaybeZero
        return value.shiftr n
      else
        if c = '+' then skip
        let n ← natMaybeZero
        -- `shiftl` currently consumes time/memory linear in n,
        -- and panics in `Nat.pow` for sufficiently large n.
        -- This could be improved by supporting positive exponents in `JsonNumber`.
        if n > 100_000 then fail "exponent too large"
        return value.shiftl n
    else
      return value

/-- A number. -/
def num : Parser JsonNumber := do
  let res : JsonNumber ← numWithDecimals
  exponent res

/-- The natural numbers below this are built once and shared by every document (`smallNums`). -/
def smallNumCount : Nat := 256

/-- The JSON numbers `0, 1, …, smallNumCount - 1`, built once: a parsed small integer is one of
these, not a new object. -/
def smallNums : Array Json := Array.ofFn (n := smallNumCount) fun i => .num ⟨i.val, 0⟩

/-- A parsed number as a value: a shared one when it is a small natural number. -/
@[inline] def numValue (n : JsonNumber) : Json :=
  if n.exponent == 0 && 0 ≤ n.mantissa && n.mantissa < smallNumCount then
    smallNums[n.mantissa.toNat]!
  else .num n

/-- `v`, or `h` when both are the same number or string: the value at the same place of the
previous element of an array is shared rather than kept twice. -/
@[inline] def reuse (h v : Json) : Json :=
  match h, v with
  | .num a, .num b => if a == b then h else v
  | .str a, .str b => if a == b then h else v
  | _, _ => v

/-! ### Arrays of fractions

A certificate with a large network holds millions of fractions as strings, `"3/4"`. An array of
them is read straight into numbers and kept as a `Json.blob`, without a string for each. Only
fractions and integers written as `Json.ofFraction` writes them are read so: the value stands for
the text that was there. Any other array is read as usual, from its start. -/

/-- How many digits are joined at a time: the number is then below `2^63`, which Lean keeps in
place. -/
def digitBlock : UInt64 := 18

/-- The digits from position `i` on: the number, after `acc` and the `k` digits of `c`, and the
position after them. -/
partial def digits (s : String) (i acc : Nat) (c k : UInt64) : Nat × Nat :=
  let b := byteAt s i
  if 48 ≤ b && b ≤ 57 then
    let d := (b - 48).toUInt64
    if k == digitBlock then digits s (i + 1) (acc * 10 ^ digitBlock.toNat + c.toNat) d 1
    else digits s (i + 1) acc (10 * c + d) (k + 1)
  else (if acc == 0 then c.toNat else acc * 10 ^ k.toNat + c.toNat, i)

/-- A natural number written without a needless 0 before it, from position `i` on. -/
def plainNat (s : String) (i : Nat) : Option (Nat × Nat) :=
  let r := digits s i 0 0 0
  if r.2 == i || (byteAt s i == 48 && r.2 != i + 1) then none else some r

/-- The position after the white space from `i` on. -/
partial def skipBlank (s : String) (i : Nat) : Nat :=
  let b := byteAt s i
  if b == 32 || b == 10 || b == 13 || b == 9 then skipBlank s (i + 1) else i

/-- The powers of 2 below `2^256`, built once: weights that come from floating point have them as
denominators, those of nearly 0 too large for Lean to keep them in place. -/
def twoPowers : Array Nat := Array.ofFn (n := 256) fun i => 2 ^ i.val

/-- The same number, a shared one when it is a power of 2 (`twoPowers`). -/
def shareTwo (d : Nat) : Nat :=
  if d < 2 ^ 63 then d
  else
    let p := twoPowers.getD d.log2 0
    if p == d then p else d

/-- The rest of an array of fractions and integers, from the element at position `i` on: twice the
sizes of the numerators, plus 1 for those below 0, the denominators, and the position after the
array; `none` if there is anything else. -/
partial def fractions (s : String) (i : Nat) (ns ds : Array Nat) :
    Option (Array Nat × Array Nat × Nat) := do
  let quoted := byteAt s i == 34
  let i := if quoted then i + 1 else i
  let neg := byteAt s i == 45
  let (n, i) ← plainNat s (if neg then i + 1 else i)
  -- `-0` is written `0`
  if neg && n == 0 then none
  let (d, i) ← if quoted then do
      unless byteAt s i == 47 do none
      let (d, i) ← plainNat s (i + 1)
      -- a fraction over 1 is written as an integer
      unless d ≥ 2 && byteAt s i == 34 do none
      pure (shareTwo d, i + 1)
    else pure (1, i)
  let ns := ns.push (2 * n + if neg then 1 else 0)
  let ds := ds.push d
  let i := skipBlank s i
  let b := byteAt s i
  if b == 44 then fractions s (skipBlank s (i + 1)) ns ds
  else if b == 93 then return (ns, ds, i + 1)
  else none

/-- An array whose first element is a string, just after its opening bracket and the white space
there, if it is an array of fractions and integers (`fractions`). It is given the room of the
hint, the array before it: the rows of a matrix then take no more than they need. -/
def fractionArray? (hint : Json) : Parser (Option Json) := fun it =>
  let start := it.2.offset.byteIdx
  let room := match hint with
    | .blob b => b.length
    | _ => 0
  match fractions it.1 start (Array.mkEmpty room) (Array.mkEmpty room) with
  | none => .success it none
  | some (ns, ds, e) =>
    match it.1.pos? ⟨skipBlank it.1 e⟩ with
    | none => .success it none
    | some p => .success ⟨it.1, p⟩ <| some <| .blob
        { shape := [ns.size], strides := [1], base := 0,
          get := fun i =>
            let n := ns.getD i 0
            (if n % 2 == 1 then -((n / 2 : Nat) : Int) else (n / 2 : Nat), ds.getD i 1) }

/-! The parser takes a *hint*: the value at the same place in the previous element of the
enclosing array (`null` when there is none). Each key, number and string equal to the one of the
hint is shared with it, so that a long array of objects of the same shape keeps one copy of each
key. The value parsed is the same either way. -/

/-- The deepest nesting of arrays and objects that is read. The parser calls itself once per level,
so this bounds the stack and the memory that a hostile file can use. No certificate comes near
it. -/
def maxDepth : Nat := 10000

mutual

  /-- The rest of an array, after its first element starts; `first` is the hint of the first
  element. Each later element has the element before it as hint. `depth`: the levels left. -/
  partial def arrayCore (depth : Nat) (acc : Array Json) (first : Json) : Parser (Array Json) := do
    let hd ← anyCore depth (if h : 0 < acc.size then acc[acc.size - 1] else first)
    let acc' := acc.push hd
    let c ← any
    if c == ']' then
      ws
      return acc'
    else if c == ',' then
      ws
      arrayCore depth acc' first
    else
      fail "unexpected character in array"

  /-- The rest of an object, after its opening brace; a duplicate key is refused. `hint` holds
  the fields of the hint. -/
  partial def objectCore (depth : Nat) (hint kvs : Std.TreeMap.Raw String Json) :
      Parser (Std.TreeMap.Raw String Json) := do
    lookahead (fun c => c == '"') "\""; skip;
    let k ← str; ws
    let k := hint.getKeyD k k
    if kvs.contains k then fail s!"duplicate object key {k.quote}"
    lookahead (fun c => c == ':') ":"; skip; ws
    let v ← anyCore depth (hint.getD k .null)
    let c ← any
    if c == '}' then
      ws
      return kvs.insert k v
    else if c == ',' then
      ws
      objectCore depth hint (kvs.insert k v)
    else
      fail "unexpected character in object"

  /-- A value and the white space after it, with `depth` more levels allowed; `hint` as above. -/
  partial def anyCore (depth : Nat) (hint : Json) : Parser Json := do
    let c ← peek!
    if (c == '[' || c == '{') && depth == 0 then
      fail s!"nesting deeper than {maxDepth} levels"
    else if c == '[' then
      skip; ws
      let c ← peek!
      if c == ']' then
        skip; ws
        return Json.arr (Array.mkEmpty 0)
      else
        let first := match hint with
          | .arr h => h[0]?.getD .null
          | _ => .null
        if c == '"' then
          if let some j ← fractionArray? hint then return j
        let a ← arrayCore (depth - 1) (Array.mkEmpty 4) first
        return Json.arr a
    else if c == '{' then
      skip; ws
      let c ← peek!
      if c == '}' then
        skip; ws
        return Json.obj ∅
      else
        let h := match hint with
          | .obj h => h
          | _ => ∅
        let kvs ← objectCore (depth - 1) h ∅
        return Json.obj kvs
    else if c == '\"' then
      skip
      let s ← str
      ws
      return reuse hint (Json.str s)
    else if c == 'f' then
      skipString "false"; ws
      return Json.bool false
    else if c == 't' then
      skipString "true"; ws
      return Json.bool true
    else if c == 'n' then
      skipString "null"; ws
      return Json.null
    else if c == '-' || ('0' <= c && c <= '9') then
      let n ← num
      ws
      return reuse hint (numValue n)
    else
      fail "unexpected input"

end

/-- A whole document: one value, with white space around it. -/
def any : Parser Json := do
  ws
  let res ← anyCore maxDepth .null
  eof
  return res

end Json.Parser

namespace Json

/-- Parses a JSON value, surrounded by optional whitespace. Objects with duplicate keys are
rejected. -/
def parse (s : String) : Except String Englib.Run.Json :=
  Parser.run Json.Parser.any s

end Json

end Englib.Run
