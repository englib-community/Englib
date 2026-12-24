/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Run.Json
public import Englib.Cert.Sha256
public import Englib.Core.Float.Defs

/-!
# Arrays in binary files beside a certificate

Wherever a certificate gives an array of numbers, it may give instead a reference to a file
beside it, bound by its SHA-256:

```json
{ "file": "weights.npy",
  "sha256": "9f86d081884c7d659a2feaa0c55ad015a3bf4f1b2b0b822cd15d6c15b0f00a08" }
```

The file is a NumPy `.npy` file (versions 1 to 3, the type and the shape in its header), or raw
little-endian data with `"dtype"` and `"shape"` given in the reference. Types:

* `float16`, `float32`, `float64`: the binary interchange formats of IEEE 754-2019, clause 3.4,
  decoded exactly by `Float.Binary.decode` (`Float.Binary.decode_spec`: a finite number of the
  format);
* `bfloat16`, `float8_e5m2`, `float8_e4m3fn` (named as in the Python package `ml_dtypes`, which
  saves them in NumPy files as a void type: the reference then gives `"dtype"`): `bfloat16` and
  `E5M2` decoded the same way, `E4M3` of the OCP 8-bit Floating Point Specification by
  `Float.Binary.decodeE4M3` (`Float.Binary.decodeE4M3_spec`);
* `int8` to `int64`, `uint8` to `uint64`.

Infinities and NaNs are refused. The checker reads the file, refuses it unless its SHA-256 is
the one given, and puts in the place of the reference the array it holds, each value exact (an
integer, or the fraction `n/d` of a binary floating-point number), nested by its shape
(row-major). Then the
certificate is checked as if it had been written with these values: the meaning of every kind
is unchanged.

The file's path is relative to the certificate's folder, without `..`: a certificate and its
arrays travel together.

## Main definitions

* `Cert.Arrays.resolve`: a certificate's text with every reference replaced by its array.
-/

@[expose] public section

namespace Englib.Cert.Arrays

open Englib.Run

/-- The element types of arrays: name, size in bytes, and how to read its little-endian bits. -/
inductive DType where
  /-- An IEEE 754 binary interchange format, or one of its pattern (`bfloat16`, `E5M2`). -/
  | float (B : Float.Binary)
  /-- `E4M3` of the OCP 8-bit Floating Point Specification (`Float.Binary.decodeE4M3`). -/
  | e4m3
  /-- Bytes of a NumPy type without a code (`|V1`, `<V2`, ...), whose type the reference gives. -/
  | void (bytes : Nat)
  /-- A two's-complement integer of `bytes` bytes. -/
  | sint (bytes : Nat)
  /-- An unsigned integer of `bytes` bytes. -/
  | uint (bytes : Nat)

/-- The size of an element in bytes. -/
def DType.size : DType → Nat
  | .float B => B.width / 8
  | .e4m3 => 1
  | .sint n | .uint n | .void n => n

/-- The type of a name of the reference (`"float64"`, `"int32"`, ...). -/
def DType.ofName : String → Option DType
  | "float16" => some (.float .binary16)
  | "float32" => some (.float .binary32)
  | "float64" => some (.float .binary64)
  | "bfloat16" => some (.float .bfloat16)
  | "float8_e5m2" => some (.float .e5m2)
  | "float8_e4m3fn" => some .e4m3
  | "int8" => some (.sint 1)
  | "int16" => some (.sint 2)
  | "int32" => some (.sint 4)
  | "int64" => some (.sint 8)
  | "uint8" => some (.uint 1)
  | "uint16" => some (.uint 2)
  | "uint32" => some (.uint 4)
  | "uint64" => some (.uint 8)
  | _ => none

/-- The type and byte order of a NumPy `descr` (`"<f8"`, `"|u1"`, `">i4"`, ...): `true` for
little-endian (or a single byte). -/
def DType.ofDescr (d : String) : Option (DType × Bool) := do
  let cs := d.toList
  let o ← cs.head?
  let little ← match o with
    | '<' | '|' => some true
    | '>' => some false
    | _ => none
  let rest := String.ofList (cs.drop 1)
  let t ← match rest with
    | "f2" => some (DType.float .binary16)
    | "f4" => some (.float .binary32)
    | "f8" => some (.float .binary64)
    | "i1" => some (.sint 1)
    | "i2" => some (.sint 2)
    | "i4" => some (.sint 4)
    | "i8" => some (.sint 8)
    | "u1" => some (.uint 1)
    | "u2" => some (.uint 2)
    | "u4" => some (.uint 4)
    | "u8" => some (.uint 8)
    | "V1" => some (.void 1)
    | "V2" => some (.void 2)
    | _ => none
  pure (t, little)

/-- The unsigned integer of `n` bytes at `off`, little-endian (or big-endian). -/
def readBits (b : ByteArray) (off n : Nat) (little : Bool) : Nat := Id.run do
  let mut v := 0
  for k in [0:n] do
    let i := if little then off + (n - 1 - k) else off + k
    v := v * 256 + (b.get! i).toNat
  return v

/-- `out` followed by the exact number `± n · 2^q` in JSON (`Float.Binary.decode`): an integer as
a number, otherwise the string `"n'/2^k"` in lowest terms (`n'` is `n` without the factors 2 that
`2^q` cancels). -/
def pushDyadic (out : String) (neg : Bool) (n : Nat) (q : Int) : String :=
  let sign := if neg && n != 0 then "-" else ""
  if 0 ≤ q then out ++ sign ++ toString (n * 2 ^ q.toNat)
  else Id.run do
    -- cancel the factors 2 of `n` against those of the denominator `2^(-q)`
    let mut m := n
    let mut k := (-q).toNat
    while k > 0 && m != 0 && m % 2 == 0 do
      m := m / 2
      k := k - 1
    if k == 0 || m == 0 then return out ++ sign ++ toString m
    return out ++ "\"" ++ sign ++ toString m ++ "/" ++ toString (2 ^ k) ++ "\""

/-- `out` followed by the element at `i` (in elements), exact, or why not. -/
def pushElement (out : String) (t : DType) (little : Bool) (b : ByteArray) (off i : Nat) :
    Except String String := do
  let bits := readBits b (off + i * t.size) t.size little
  match t with
  | .float B => match B.decodeParts bits with
    | some (neg, n, q) => pure (pushDyadic out neg n q)
    | none => throw s!"element {i} is an infinity or a NaN"
  | .e4m3 => match Float.Binary.decodeE4M3Parts bits with
    | some (neg, n, q) => pure (pushDyadic out neg n q)
    | none => throw s!"element {i} is a NaN"
  | .void _ => throw "the element type is not known: give \"dtype\""
  | .sint n =>
    let v : Int := if bits < 2 ^ (8 * n - 1) then bits else (bits : Int) - 2 ^ (8 * n)
    pure (out ++ toString v)
  | .uint _ => pure (out ++ toString bits)

/-- `out` followed by the subarray of the elements that starts at `base`, as JSON text, along
`axes` (the length and the stride of each). -/
def nestAt (t : DType) (little : Bool) (b : ByteArray) (off : Nat) (out : String) :
    List (Nat × Nat) → Nat → Except String String
  | [], base => pushElement out t little b off base
  | (n, s) :: rest, base => do
    let mut o := out.push '['
    for i in [0:n] do
      if i > 0 then o := o.push ','
      o ← nestAt t little b off o rest (base + i * s)
    pure (o.push ']')

/-- The elements as JSON text, nested by `shape`, row-major (or column-major if `fortran`). -/
def nest (t : DType) (little fortran : Bool) (b : ByteArray) (off : Nat) (shape : List Nat) :
    Except String String :=
  let k := shape.length
  -- the stride of each axis, in elements
  let strides : List Nat :=
    if fortran then (List.range k).map fun a => (shape.take a).foldl (· * ·) 1
    else (List.range k).map fun a => (shape.drop (a + 1)).foldl (· * ·) 1
  nestAt t little b off "" (shape.zip strides) 0

/-- The text between the first `open` after `key` and the next `close`, in a NumPy header. -/
def field (h key : String) (stop : Char) : Option String := do
  let parts := h.splitOn key
  let after ← parts[1]?
  let v := after.dropWhile (fun c => c == ':' || c == ' ' || c == '\'' || c == '"' || c == '(')
  pure (String.ofList (v.toString.toList.takeWhile (· != stop)))

/-- The type, byte order, order and shape of a NumPy `.npy` file, and where its data start. -/
def npyHeader (b : ByteArray) : Except String (DType × Bool × Bool × List Nat × Nat) := do
  let magic : List UInt8 := [0x93, 0x4E, 0x55, 0x4D, 0x50, 0x59]
  unless b.size ≥ 10 && (List.range 6).all (fun i => b.get! i == magic.getD i 0) do
    throw "not a NumPy .npy file (no \\x93NUMPY at its start)"
  let major := (b.get! 6).toNat
  let (hlen, hstart) ← match major with
    | 1 => pure (readBits b 8 2 true, 10)
    | 2 | 3 => if b.size ≥ 12 then pure (readBits b 8 4 true, 12) else throw "truncated header"
    | v => throw s!"NumPy format version {v} is not supported (1 to 3 are)"
  unless hstart + hlen ≤ b.size do throw "truncated header"
  let some h := String.fromUTF8? (b.extract hstart (hstart + hlen)) | throw "header not UTF-8"
  let some descr := field h "'descr'" '\'' | throw "header without 'descr'"
  let some (t, little) := DType.ofDescr descr
    | throw s!"element type {descr} is not supported (floats f2, f4, f8 and integers)"
  let some ford := field h "'fortran_order'" ',' | throw "header without 'fortran_order'"
  let fortran := ford.trimAscii.toString.startsWith "True"
  let some sh := field h "'shape'" ')' | throw "header without 'shape'"
  let dims := (sh.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")
  let shape ← dims.mapM fun d => match d.toNat? with
    | some n => pure n
    | none => throw s!"bad dimension {d} in the shape"
  pure (t, little, fortran, shape, hstart + hlen)

/-- The array a reference stands for, as JSON text, after checking its file's SHA-256. -/
def load (dir : System.FilePath) (r : Json) : IO (Except String String) := do
  let some kv := r.getObj?.toOption | return .error "not an object"
  let keys := kv.toList.map (·.1)
  if let some k := keys.find? (fun k => !["file", "sha256", "dtype", "shape"].contains k) then
    return .error s!"unknown field \"{k}\" in a file reference"
  let some f := (r.getObjVal? "file" >>= Json.getStr?).toOption
    | return .error "file: expected a path"
  let some sha := (r.getObjVal? "sha256" >>= Json.getStr?).toOption
    | return .error s!"{f}: sha256 expected"
  let p := System.FilePath.mk f
  if p.isAbsolute || p.components.contains ".." then
    return .error s!"{f}: the path must be relative to the certificate's folder, without .."
  let bytes ← try IO.FS.readBinFile (dir / p) catch _ =>
    return .error s!"{f}: cannot read the file"
  let got := Sha256.hex bytes
  unless got == sha.toLower do
    return .error s!"{f}: its SHA-256 is {got}, not the {sha} the certificate gives"
  let shapeOf (j : Json) : Except String (List Nat) := do
    let a ← j.getArr?
    a.toList.mapM Json.getNat?
  let res : Except String (DType × Bool × Bool × List Nat × Nat) :=
    if f.endsWith ".npy" then do
      let hd ← npyHeader bytes
      match r.getObjVal? "shape" with
      | .ok s => do
        let s ← shapeOf s
        unless s == hd.2.2.2.1 do throw s!"shape {s} given, the file has {hd.2.2.2.1}"
      | .error _ => pure ()
      -- a void type (`ml_dtypes` saves `bfloat16` and the 8-bit floats so) needs `dtype`
      match hd.1, (r.getObjVal? "dtype" >>= Json.getStr?).toOption with
      | .void n, some dn => match DType.ofName dn with
        | some t => if t.size == n then pure (t, hd.2) else
            throw s!"dtype: \"{dn}\" has {t.size} bytes, the file's elements {n}"
        | none => throw s!"dtype: \"{dn}\" is not supported"
      | _, some _ => throw "dtype: give it only for a raw file or a NumPy file of a void type"
      | _, none => pure hd
    else do
      let some dn := (r.getObjVal? "dtype" >>= Json.getStr?).toOption
        | throw "dtype: required for a raw file (float16, float32, float64, bfloat16, \
            float8_e5m2, float8_e4m3fn, int8 ... uint64)"
      let some t := DType.ofName dn | throw s!"dtype: \"{dn}\" is not supported"
      let s ← (r.getObjVal? "shape" >>= shapeOf).mapError fun _ => "shape: required for a raw file"
      pure (t, true, false, s, 0)
  match res with
  | .error e => return .error s!"{f}: {e}"
  | .ok (t, little, fortran, shape, off) =>
    let n := shape.foldl (· * ·) 1
    unless off + n * t.size == bytes.size do
      return .error s!"{f}: {bytes.size - off} bytes of data, the shape {shape} needs \
        {n * t.size}"
    return (nest t little fortran bytes off shape).mapError fun e => s!"{f}: {e}"

/-- Whether a JSON value is a file reference (an object with `"file"` and `"sha256"`). -/
def isRef (j : Json) : Bool :=
  match j with
  | .obj kv => kv.contains "file" && kv.contains "sha256"
  | _ => false

/-- Whether some value is a file reference. -/
partial def hasRef : Json → Bool
  | .arr a => a.any hasRef
  | .obj kv => isRef (.obj kv) || kv.toList.any (fun p => hasRef p.2)
  | _ => false

/-- `out` followed by `j` as compact JSON text, with every file reference replaced by its
array. -/
partial def expand (dir : System.FilePath) (out : String) (j : Json) :
    IO (Except String String) := do
  if isRef j then
    return (← load dir j).map (out ++ ·)
  match j with
  | .arr a => do
    let mut o := out.push '['
    let mut first := true
    for x in a do
      unless first do o := o.push ','
      first := false
      match ← expand dir o x with
      | .ok y => o := y
      | .error e => return .error e
    return .ok (o.push ']')
  | .obj kv => do
    let mut o := out.push '{'
    let mut first := true
    for (k, v) in kv.toList do
      unless first do o := o.push ','
      first := false
      o := Json.renderString k o |>.push ':'
      match ← expand dir o v with
      | .ok y => o := y
      | .error e => return .error e
    return .ok (o.push '}')
  | _ => return .ok (out ++ j.compress)

/-- Whether the bytes from `i` on hold `"sha256"` (the bytes `22 73 68 61 32 35 36 22`). -/
def shaAt (b : ByteArray) (i : Nat) : Bool :=
  b[i + 1]! == 0x73 && b[i + 2]! == 0x68 && b[i + 3]! == 0x61 && b[i + 4]! == 0x32 &&
    b[i + 5]! == 0x35 && b[i + 6]! == 0x36 && b[i + 7]! == 0x22

/-- Whether the bytes from `i` on hold the key `"sha256"`. -/
def findSha (b : ByteArray) (i : Nat) : Bool :=
  if h : i + 8 ≤ b.size then
    if b[i] == 0x22 && shaAt b i then true else findSha b (i + 1)
  else false
termination_by b.size - i

/-- Whether the text holds the key `"sha256"`. -/
def mentionsSha (s : String) : Bool := findSha s.toUTF8 0

/-- **A certificate's text with every file reference replaced by its array** (files relative to
`dir`); the text unchanged if it has no reference (no `"sha256"` in it). -/
def resolve (dir : System.FilePath) (contents : String) : IO (Except String String) := do
  if !mentionsSha contents then return .ok contents
  match Json.parse contents with
  | .error _ => return .ok contents
  | .ok j =>
    if !(hasRef j) then return .ok contents
    match ← expand dir "" j with
    | .ok y => return .ok y
    | .error e => return .error s!"file reference: {e}"

end Englib.Cert.Arrays
