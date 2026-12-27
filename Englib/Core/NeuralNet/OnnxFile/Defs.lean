/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Defs
public import Englib.Core.NeuralNet.Onnx.Defs
public import Std.Data.HashMap.Basic

/-!
# Reading an ONNX file: definitions

The definitions of `Englib.Core.NeuralNet.OnnxFile` (see there for what is read, what is refused,
and what is proved), without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace OnnxFile

open Onnx (Op Gemm Lin Win Conv card bcastR)

/-! ### Bytes -/

/-- Byte `i` of a file, 0 after its end. -/
def byteAt (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

/-- The number that `n` bytes from `off` on encode, the least significant first. -/
def leNat (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => byteAt b off + 256 * leNat b (off + 1) n

/-- The number `± n · 2^q` of the fields `(negative, n, q)` (`Float.Binary.decodeParts`), with one
reduction to lowest terms: networks have millions of weights. -/
def partsValue : Bool × Nat × Int → Rat
  | (neg, n, .ofNat k) => (if neg then -((n * 2 ^ k : Nat) : Int) else (n * 2 ^ k : Nat) : Int)
  | (neg, n, .negSucc k) => mkRat (if neg then -(n : Int) else n) (2 ^ (k + 1))

/-- The values of `n` numbers of `w` bytes each, from `lo` on, in the binary interchange format `B`
(little-endian); `none` if one of them is an infinity or a NaN. -/
def floats (B : Float.Binary) (b : ByteArray) (lo w n : Nat) : Option (Array Rat) :=
  (Array.range n).mapM fun k => (B.decodeParts (leNat b (lo + k * w) w)).map partsValue

/-- The integer of `w` bytes in two's complement that has the value `v` as an unsigned number. -/
def signed (w v : Nat) : Int := if v < 2 ^ (8 * w - 1) then v else (v : Int) - 2 ^ (8 * w)

/-! ### The wire format of Protocol Buffers

A message is a sequence of fields; each has a number, a wire type and a value. The variable-length
integers take at most 10 bytes. Groups (wire types 3 and 4) are deprecated and refused. -/

/-- The most bytes of a variable-length integer. -/
def maxVarint : Nat := 10

/-- A variable-length integer from byte `i` on, before `stop`: its value and the next byte. -/
def varint (b : ByteArray) (stop : Nat) : Nat → Nat → Nat → Nat → Except String (Nat × Nat)
  | 0, _, _, _ => throw "a variable-length integer has more than 10 bytes"
  | fuel + 1, i, unit, acc =>
    if i < stop then
      let c := byteAt b i
      let acc := acc + c % 128 * unit
      if c < 128 then
        if acc < 2 ^ 64 then return (acc, i + 1)
        else throw "a variable-length integer needs more than 64 bits"
      else varint b stop fuel (i + 1) (unit * 128) acc
    else throw "the file ends within a variable-length integer"

/-- A field of a message. -/
structure Field where
  /-- Its number. -/
  num : Nat
  /-- Its wire type: 0 (variable-length integer), 1 (8 bytes), 2 (a length, then as many bytes),
  5 (4 bytes). -/
  wire : Nat
  /-- The value, for the wire type 0. -/
  val : Nat
  /-- Where its bytes start, for the others. -/
  lo : Nat
  /-- Where they end. -/
  hi : Nat
  deriving Inhabited

/-- The fields of the message in the bytes from `i` to `stop`. Each takes at least 2 bytes, so
`fuel = stop − i` steps are enough. -/
def fieldsFrom (b : ByteArray) (stop : Nat) :
    Nat → Nat → Array Field → Except String (Array Field)
  | 0, i, acc => if i = stop then return acc else throw "too many fields"
  | fuel + 1, i, acc => do
    if i = stop then return acc
    let (tag, i) ← varint b stop maxVarint i 1 0
    let num := tag / 8
    let fixed (n : Nat) : Except String (Array Field) :=
      if i + n ≤ stop then fieldsFrom b stop fuel (i + n) (acc.push ⟨num, tag % 8, 0, i, i + n⟩)
      else throw "a field is longer than its message"
    if num = 0 then throw "a field has the number 0"
    match tag % 8 with
    | 0 =>
      let (v, j) ← varint b stop maxVarint i 1 0
      fieldsFrom b stop fuel j (acc.push ⟨num, 0, v, i, j⟩)
    | 1 => fixed 8
    | 2 =>
      let (n, j) ← varint b stop maxVarint i 1 0
      if j + n ≤ stop then fieldsFrom b stop fuel (j + n) (acc.push ⟨num, 2, 0, j, j + n⟩)
      else throw "a field is longer than its message"
    | 5 => fixed 4
    | w => throw s!"the wire type {w} is not supported"

/-- The fields of a message `what`, all with a number of `known`. -/
def fields (what : String) (known : List Nat) (b : ByteArray) (lo hi : Nat) :
    Except String (Array Field) := do
  unless lo ≤ hi ∧ hi ≤ b.size do throw s!"{what}: outside the file"
  let fs ← (fieldsFrom b hi (hi - lo) lo #[]).mapError (s!"{what}: " ++ ·)
  for f in fs do
    unless known.contains f.num do
      throw s!"{what}: field {f.num} is not known, or its meaning is not supported"
  return fs

/-- The fields with number `num`. -/
def many (fs : Array Field) (num : Nat) : Array Field := fs.filter (·.num == num)

/-- The only field with number `num`, if there is one. -/
def single (what : String) (fs : Array Field) (num wire : Nat) : Except String (Option Field) :=
  match (many fs num).toList with
  | [] => return none
  | [f] => if f.wire = wire then return some f
      else throw s!"{what}: field {num} has the wire type {f.wire}, not {wire}"
  | _ => throw s!"{what}: field {num} is given twice"

/-- The text of a field. -/
def text (what : String) (b : ByteArray) (f : Field) : Except String String :=
  if f.wire = 2 then
    match String.fromUTF8? (b.extract f.lo f.hi) with
    | some s => return s
    | none => throw s!"{what}: a text is not UTF-8"
  else throw s!"{what}: a text is expected in field {f.num}"

/-- The text of the only field with number `num`, empty if there is none. -/
def textOf (what : String) (b : ByteArray) (fs : Array Field) (num : Nat) :
    Except String String := do
  match ← single what fs num 2 with
  | some f => text what b f
  | none => return ""

/-- The integers packed in the bytes from `i` to `stop`. -/
def packed (b : ByteArray) (stop : Nat) : Nat → Nat → Array Nat → Except String (Array Nat)
  | 0, i, acc => if i = stop then return acc else throw "too many integers"
  | fuel + 1, i, acc => do
    if i = stop then return acc
    let (v, j) ← varint b stop maxVarint i 1 0
    packed b stop fuel j (acc.push v)

/-- A repeated field of 64-bit integers, packed or not. -/
def ints (what : String) (b : ByteArray) (fs : Array Field) (num : Nat) :
    Except String (Array Int) := do
  let mut out : Array Int := #[]
  for f in fs do
    if f.num = num then
      if f.wire = 0 then out := out.push (signed 8 f.val)
      else if f.wire = 2 then
        out := out ++ (← packed b f.hi (f.hi - f.lo) f.lo #[]).map (signed 8 ·)
      else throw s!"{what}: integers are expected in field {num}"
  return out

/-! ### Tensors

`TensorProto`: the shape, the element type, and the entries, row-major, in `raw_data`
(little-endian) or in the field of their type. -/

/-- The most entries of a tensor, so that a small file cannot ask for more than the memory holds. A
limit of the program, not of the method. -/
def maxCard : Nat := 2 ^ 24

/-- A constant tensor. -/
structure Tensor where
  /-- Its shape. -/
  dims : List Nat
  /-- Whether it holds floating-point numbers (else integers, or truth values as 0 and 1). -/
  float : Bool
  /-- Its entries, row-major, each with its exact value. -/
  vals : Array Rat
  deriving Repr, Inhabited

/-- The floating-point formats taken, by their number in `TensorProto.DataType`, with their size in
bytes: `FLOAT` (1), `FLOAT16` (10), `DOUBLE` (11), `BFLOAT16` (16). -/
def floatType : Nat → Option (Float.Binary × Nat)
  | 1 => some (.binary32, 4)
  | 10 => some (.binary16, 2)
  | 11 => some (.binary64, 8)
  | 16 => some (.bfloat16, 2)
  | _ => none

/-- The integer types taken, with their size in bytes and whether they are signed: `INT32` (6),
`INT64` (7), `BOOL` (9). -/
def intType : Nat → Option (Nat × Bool)
  | 6 => some (4, true)
  | 7 => some (8, true)
  | 9 => some (1, false)
  | _ => none

/-- A shape from its dimensions. -/
def shapeOf (what : String) (ds : Array Int) : Except String (List Nat) := do
  let s ← ds.toList.mapM fun d =>
    if 0 < d then (return d.toNat : Except String Nat)
    else throw s!"{what}: the dimension {d} (at least 1 is expected)"
  if card s ≤ maxCard then return s
  else throw s!"{what}: more than {maxCard} entries"

/-- The numbers of the fields of a `TensorProto` that are taken: `dims`, `data_type`, `float_data`,
`int32_data`, `int64_data`, `name`, `raw_data`, `double_data`, `doc_string`, `data_location`,
`metadata_props`. -/
def tensorFields : List Nat := [1, 2, 4, 5, 7, 8, 9, 10, 12, 14, 16]

/-- A `TensorProto`: its name and its value. -/
def tensor (b : ByteArray) (lo hi : Nat) : Except String (String × Tensor) := do
  let fs ← fields "tensor" tensorFields b lo hi
  let name ← textOf "tensor" b fs 8
  let what := s!"tensor {name}"
  if let some f ← single what fs 14 0 then
    if f.val ≠ 0 then throw s!"{what}: its data are in another file"
  let dims ← shapeOf what (← ints what b fs 1)
  let n := card dims
  let ty := (← single what fs 2 0).elim 0 (·.val)
  let raw ← single what fs 9 2
  if let some (B, w) := floatType ty then
    let get (lo n : Nat) : Except String (Array Rat) :=
      match floats B b lo w n with
      | some v => return v
      | none => throw s!"{what}: an entry is an infinity or a NaN"
    let vals ← match raw with
      | some f =>
        unless f.hi - f.lo = n * w do
          throw s!"{what}: {f.hi - f.lo} bytes for {n} entries of {w} bytes"
        get f.lo n
      | none =>
        if w = 2 then                 -- as integers, in `int32_data`
          let vs ← ints what b fs 5
          match vs.mapM fun v => if 0 ≤ v ∧ v < 2 ^ 16 then B.decode v.toNat else none with
          | some v => pure v
          | none => throw s!"{what}: an entry is not a finite number of its type"
        else
          let mut out : Array Rat := #[]
          for f in many fs (if w = 4 then 4 else 10) do
            unless f.wire ≠ 0 ∧ (f.hi - f.lo) % w = 0 do throw s!"{what}: entries cut short"
            out := out ++ (← get f.lo ((f.hi - f.lo) / w))
          pure out
    unless vals.size = n do throw s!"{what}: {vals.size} entries for {n}"
    return (name, ⟨dims, true, vals⟩)
  if let some (w, sg) := intType ty then
    let vals ← match raw with
      | some f =>
        unless f.hi - f.lo = n * w do
          throw s!"{what}: {f.hi - f.lo} bytes for {n} entries of {w} bytes"
        pure ((Array.range n).map fun k =>
          let v := leNat b (f.lo + k * w) w
          if sg then signed w v else (v : Int))
      | none => ints what b fs (if w = 8 then 7 else 5)
    unless vals.size = n do throw s!"{what}: {vals.size} entries for {n}"
    return (name, ⟨dims, false, vals.map fun (v : Int) => (v : Rat)⟩)
  throw s!"{what}: the element type {ty} is not supported (FLOAT, DOUBLE, FLOAT16, BFLOAT16, \
    INT32, INT64, BOOL)"

/-! ### Nodes -/

/-- The value of an attribute. -/
inductive Attr where
  /-- `FLOAT`: the exact value of the binary32 number. -/
  | float (q : Rat)
  /-- `INT`. -/
  | int (i : Int)
  /-- `STRING`. -/
  | string (s : String)
  /-- `TENSOR`. -/
  | tensor (t : Tensor)
  /-- `FLOATS`. -/
  | floats (qs : Array Rat)
  /-- `INTS`. -/
  | ints (is : Array Int)
  /-- Another type, by its number. -/
  | other (type : Nat)
  deriving Inhabited

/-- The numbers of the fields of an `AttributeProto`, but `ref_attr_name` (for functions). -/
def attrFields : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 20, 22, 23]

/-- An `AttributeProto`: its name and its value, in the field that its type names. A value that is
not in the file is the default of Protocol Buffers: 0, or an empty text or list. -/
def attrOf (b : ByteArray) (lo hi : Nat) : Except String (String × Attr) := do
  let fs ← fields "attribute" attrFields b lo hi
  let name ← textOf "attribute" b fs 1
  let what := s!"attribute {name}"
  let floatsAt (num : Nat) : Except String (Array Rat) := do
    let mut out : Array Rat := #[]
    for f in many fs num do
      unless f.wire ≠ 0 ∧ (f.hi - f.lo) % 4 = 0 do throw s!"{what}: a number is cut short"
      match OnnxFile.floats .binary32 b f.lo 4 ((f.hi - f.lo) / 4) with
      | some v => out := out ++ v
      | none => throw s!"{what}: an infinity or a NaN"
    return out
  match (← single what fs 20 0).elim 0 (·.val) with
  | 1 =>
    let v ← floatsAt 2
    if v.size > 1 then throw s!"{what}: given twice"
    return (name, .float (v.getD 0 0))
  | 2 => return (name, .int ((← single what fs 3 0).elim 0 fun f => signed 8 f.val))
  | 3 => return (name, .string (← textOf what b fs 4))
  | 4 =>
    let some f ← single what fs 5 2 | throw s!"{what}: no tensor"
    return (name, .tensor (← tensor b f.lo f.hi).2)
  | 6 => return (name, .floats (← floatsAt 7))
  | 7 => return (name, .ints (← ints what b fs 8))
  | t => return (name, .other t)

/-- A node of the graph: an operator applied to named tensors. -/
structure Node where
  /-- The operator. -/
  op : String
  /-- The names of its inputs; empty for one that is left out. -/
  ins : List String
  /-- The names of its outputs. -/
  outs : List String
  /-- Its attributes. -/
  attrs : List (String × Attr)
  deriving Inhabited

/-- The names of the domain of the standard operators. -/
def standard (domain : String) : Bool := domain == "" || domain == "ai.onnx"

/-- The numbers of the fields of a `NodeProto`, but `overload` (used with functions only). -/
def nodeFields : List Nat := [1, 2, 3, 4, 5, 6, 7, 9, 10]

/-- A `NodeProto`. -/
def nodeOf (b : ByteArray) (lo hi : Nat) : Except String Node := do
  let fs ← fields "node" nodeFields b lo hi
  let op ← textOf "node" b fs 4
  let dom ← textOf "node" b fs 7
  unless standard dom do throw s!"{op}: an operator of the domain {dom} is not supported"
  let ins ← (many fs 1).toList.mapM (text op b)
  let outs ← (many fs 2).toList.mapM (text op b)
  let attrs ← (many fs 5).toList.mapM fun f => do
    unless f.wire = 2 do throw s!"{op}: an attribute is not a message"
    (attrOf b f.lo f.hi).mapError (s!"{op}: " ++ ·)
  for (a, _) in attrs do
    if (attrs.filter (·.1 == a)).length ≠ 1 then throw s!"{op}: attribute {a} is given twice"
  return ⟨op, ins, outs, attrs⟩

/-! ### Values of tensors while the graph is read -/

/-- What is known of a named tensor. -/
inductive Val where
  /-- A constant. -/
  | const (t : Tensor)
  /-- The value of a node of the network read, with its shape. -/
  | node (i : Nat) (shape : List Nat)
  deriving Inhabited

/-- The operations read and the tensors known. -/
structure State where
  /-- The version of the operator set. -/
  opset : Nat
  /-- The operations; operation `i` gives node `i + 1`. -/
  ops : Array Op := #[]
  /-- The tensors, by name. -/
  env : Std.HashMap String Val := {}
  /-- Whether a factor `1 / √(var + epsilon)` of a batch normalisation was taken within
  `2^(−sqrtBits)`. -/
  approx : Bool := false

namespace State

/-- Name a tensor; a name is given once. -/
def define (st : State) (name : String) (v : Val) : Except String State :=
  if name.isEmpty then throw "an output without a name"
  else if st.env.contains name then throw s!"the tensor {name} is given twice"
  else return { st with env := st.env.insert name v }

/-- One more operation; its node. -/
def push (st : State) (op : Op) : State × Nat :=
  ({ st with ops := st.ops.push op }, st.ops.size + 1)

/-- One more operation, whose value of shape `s` is the tensor `name`. -/
def emit (st : State) (name : String) (op : Op) (s : List Nat) : Except String State := do
  unless card s ≤ maxCard do throw s!"the output has more than {maxCard} entries"
  let (st, i) := st.push op
  st.define name (.node i s)

/-- A tensor by its name. -/
def get (st : State) (name : String) : Except String Val :=
  match st.env[name]? with
  | some v => return v
  | none => throw s!"the tensor {name} is not computed before it (or by an output that is not \
      supported)"

/-- A tensor that depends on the input: its node and shape. -/
def getNode (st : State) (name : String) : Except String (Nat × List Nat) := do
  match ← st.get name with
  | .node i s => return (i, s)
  | .const _ => throw s!"the input {name} is a constant; a computed tensor is expected"

/-- A constant tensor. -/
def getConst (st : State) (name : String) : Except String Tensor := do
  match ← st.get name with
  | .const t => return t
  | .node _ _ => throw s!"the input {name} depends on the network's input; only a constant is \
      supported there"

/-- A constant tensor of floating-point numbers. -/
def getFloats (st : State) (name : String) : Except String Tensor := do
  let t ← st.getConst name
  if t.float then return t else throw s!"the constant {name} is not of a floating-point type"

/-- A constant list of integers. -/
def getInts (st : State) (name : String) : Except String (Array Int) := do
  let t ← st.getConst name
  if t.float ∨ t.dims.length > 1 then throw s!"{name}: a list of integers is expected"
  return t.vals.map (·.num)

end State

/-! ### Attributes of a node -/

namespace Node

/-- Refuse an attribute that is not in the list. -/
def allow (nd : Node) (names : List String) : Except String Unit :=
  match nd.attrs.find? fun a => !names.contains a.1 with
  | some a => throw s!"the attribute {a.1} is not supported"
  | none => return ()

/-- An integer attribute, or its default. -/
def int (nd : Node) (name : String) (d : Int) : Except String Int :=
  match nd.attrs.lookup name with
  | some (.int i) => return i
  | none => return d
  | _ => throw s!"the attribute {name} is not an integer"

/-- A list of `n` positive integers, or as many ones. -/
def nats (nd : Node) (name : String) (n least d : Nat) : Except String (List Nat) :=
  match nd.attrs.lookup name with
  | some (.ints is) =>
    if is.size ≠ n then throw s!"the attribute {name} has {is.size} values, not {n}"
    else if is.any (· < least) then throw s!"the attribute {name} has a value below {least}"
    else return is.toList.map (·.toNat)
  | none => return List.replicate n d
  | _ => throw s!"the attribute {name} is not a list of integers"

/-- A list of integers, if it is given. -/
def intList (nd : Node) (name : String) : Except String (Option (Array Int)) :=
  match nd.attrs.lookup name with
  | some (.ints is) => return some is
  | none => return none
  | _ => throw s!"the attribute {name} is not a list of integers"

/-- A floating-point attribute, or its default. -/
def float (nd : Node) (name : String) (d : Rat) : Except String Rat :=
  match nd.attrs.lookup name with
  | some (.float q) => return q
  | none => return d
  | _ => throw s!"the attribute {name} is not a number"

/-- A text attribute, or its default. -/
def string (nd : Node) (name d : String) : Except String String :=
  match nd.attrs.lookup name with
  | some (.string s) => return s
  | none => return d
  | _ => throw s!"the attribute {name} is not a text"

/-- Input `i` of a node, empty when it is left out. -/
def input (nd : Node) (i : Nat) : String := nd.ins.getD i ""

/-- The name of the only output that is used: the others must be left out. -/
def output (nd : Node) : Except String String :=
  match nd.outs with
  | o :: rest => if rest.all (·.isEmpty) then return o else throw "more than one output"
  | [] => throw "no output"

/-- Refuse a number of inputs outside `[lo, hi]`. -/
def arity (nd : Node) (lo hi : Nat) : Except String Unit :=
  if lo ≤ nd.ins.length ∧ nd.ins.length ≤ hi then return ()
  else throw s!"{nd.ins.length} inputs"

end Node

/-- An axis of a tensor of rank `r`, counted from the end when it is negative: in `[−r, r − 1]`. -/
def axisOf (r : Nat) (a : Int) : Except String Nat :=
  let a' := if a < 0 then a + r else a
  if 0 ≤ a' ∧ a' < r then return a'.toNat else throw s!"axis {a} of a tensor of rank {r}"

/-! ### Operators -/

/-- The shape of the result of broadcasting two shapes (last dimensions first), if they agree. -/
def bothR : List Nat → List Nat → Option (List Nat)
  | [], t => some t
  | s, [] => some s
  | d :: s, e :: t =>
    if d = e ∨ e = 1 then (bothR s t).map (d :: ·) else if d = 1 then (bothR s t).map (e :: ·)
    else none

/-- The shape of the result of broadcasting two shapes. -/
def both (s t : List Nat) : Except String (List Nat) :=
  match bothR s.reverse t.reverse with
  | some r => return r.reverse
  | none => throw s!"the shapes {s} and {t} cannot be broadcast together"

/-- `Gemm`: `Y = alpha A' B' + beta C`, with `B` and `C` constants. -/
def gemm (st : State) (nd : Node) : Except String State := do
  nd.allow ["alpha", "beta", "transA", "transB"]
  nd.arity 2 3
  let (a, sa) ← st.getNode (nd.input 0)
  let B ← st.getFloats (nd.input 1)
  let [a0, a1] := sa | throw s!"the input A has the shape {sa}, not a matrix"
  let [b0, b1] := B.dims | throw s!"the input B has the shape {B.dims}, not a matrix"
  let tA := (← nd.int "transA" 0) ≠ 0
  let tB := (← nd.int "transB" 0) ≠ 0
  let (m, k) := if tA then (a1, a0) else (a0, a1)
  let (k', n) := if tB then (b1, b0) else (b0, b1)
  unless k = k' do throw s!"the shapes {sa} and {B.dims} do not fit"
  let al ← nd.float "alpha" 1
  let p : Gemm := { m, k, n, tA, tB, al, B := B.vals }
  if (nd.input 2).isEmpty then st.emit (← nd.output) (.gemm a p) [m, n]
  else
    let C ← st.getFloats (nd.input 2)
    unless (← both C.dims [m, n]) = [m, n] do
      throw s!"the input C of shape {C.dims} cannot be broadcast to {[m, n]}"
    let be ← nd.float "beta" 1
    st.emit (← nd.output) (.gemm a { p with be, cs := C.dims, C := C.vals }) [m, n]

/-- `MatMul` with a constant matrix or vector on the right, or a constant matrix on the left of a
single column. -/
def matMul (st : State) (nd : Node) : Except String State := do
  nd.allow []
  nd.arity 2 2
  let out ← nd.output
  match ← st.get (nd.input 0), ← st.get (nd.input 1) with
  | .node a sa, .const B =>
    unless B.float do throw "the constant is not of a floating-point type"
    let some k := sa.getLast? | throw "a scalar input"
    let lead := sa.dropLast
    let (k', n, tail) ← match B.dims with
      | [k', n] => pure (k', n, [n])
      | [k'] => pure (k', 1, [])
      | s => throw s!"the constant has the shape {s}; a matrix or a vector is expected"
    unless k = k' do throw s!"the shapes {sa} and {B.dims} do not fit"
    st.emit out (.gemm a { m := card lead, k, n, B := B.vals }) (lead ++ tail)
  | .const A, .node b sb =>
    unless A.float do throw "the constant is not of a floating-point type"
    let [n, k] := A.dims | throw s!"the constant has the shape {A.dims}; a matrix is expected"
    unless sb = [k] ∨ sb = [k, 1] do
      throw s!"a constant of shape {A.dims} on the left of a tensor of shape {sb}: only one \
        column is supported"
    st.emit out (.gemm b { m := 1, k, n, tB := true, B := A.vals })
      (if sb.length = 1 then [n] else [n, 1])
  | _, _ => throw "the product of two tensors that depend on the input is not supported"

/-- `Add`, `Sub`, `Mul`, `Div`, with broadcasting: of a tensor and a constant, and the sum or the
difference of two tensors. -/
def arith (st : State) (nd : Node) : Except String State := do
  nd.allow []
  nd.arity 2 2
  let out ← nd.output
  let one : List Nat × Array Rat := ([], #[1])
  let lin (i : Nat) (xs c : List Nat) (s t : List Nat × Array Rat) := do
    let o ← both xs c
    st.emit out (.lin i { out := o, xs, ss := s.1, s := s.2, ts := t.1, t := t.2 }) o
  match ← st.get (nd.input 0), ← st.get (nd.input 1) with
  | .const _, .const _ => throw "an operation on two constants is not supported"
  | .node a sa, .const c =>
    unless c.float do throw "the constant is not of a floating-point type"
    match nd.op with
    | "Add" => lin a sa c.dims one (c.dims, c.vals)
    | "Sub" => lin a sa c.dims one (c.dims, c.vals.map (- ·))
    | "Mul" => lin a sa c.dims (c.dims, c.vals) ([], #[0])
    | _ =>
      if c.vals.any (· = 0) then throw "a division by 0"
      lin a sa c.dims (c.dims, c.vals.map (1 / ·)) ([], #[0])
  | .const c, .node b sb =>
    unless c.float do throw "the constant is not of a floating-point type"
    match nd.op with
    | "Add" => lin b sb c.dims one (c.dims, c.vals)
    | "Sub" => lin b sb c.dims ([], #[-1]) (c.dims, c.vals)
    | "Mul" => lin b sb c.dims (c.dims, c.vals) ([], #[0])
    | _ => throw "a division by a tensor that depends on the input is not supported"
  | .node a sa, .node b sb =>
    unless nd.op = "Add" ∨ nd.op = "Sub" do
      throw "the product or the quotient of two tensors that depend on the input is not supported"
    let o ← both sa sb
    unless card o ≤ maxCard do throw s!"the output has more than {maxCard} entries"
    let wide (st : State) (i : Nat) (s : List Nat) (f : Rat) : State × Nat :=
      if s = o ∧ f = 1 then (st, i) else st.push (.lin i { out := o, xs := s, s := #[f] })
    let (st, a) := wide st a sa 1
    let (st, b) := wide st b sb (if nd.op = "Sub" then -1 else 1)
    st.emit out (.add a b) o

/-- The bits after the point of `invSqrt`. -/
def sqrtBits : Nat := 64

/-- `1 / √d` to within `2^(−sqrtBits)`, for `d > 0` (`invSqrt_close`). -/
def invSqrt (d : Rat) : Rat :=
  (Nat.sqrt ((2 ^ (2 * sqrtBits) / d).floor.toNat) : Rat) / 2 ^ sqrtBits

/-- The default `epsilon` of `BatchNormalization`, 1e-05 as a binary32 number. -/
def epsilonDefault : Rat := (Float.Binary.binary32.decode 0x3727C5AC).getD 0

/-- `BatchNormalization` at inference: `Y = (X − mean) / √(var + epsilon) · scale + B`, for each
channel. The factor `1 / √(var + epsilon)`, not a fraction in general, is `invSqrt`. -/
def batchNorm (st : State) (nd : Node) : Except String State := do
  nd.allow ["epsilon", "momentum", "training_mode", "spatial"]
  nd.arity 5 5
  unless (← nd.int "training_mode" 0) = 0 do throw "training_mode = 1 is not supported"
  unless (← nd.int "spatial" 1) = 1 do throw "spatial = 0 is not supported"
  let (a, s) ← st.getNode (nd.input 0)
  let _ :: C :: rest := s | throw s!"an input of shape {s}; at least two dimensions are expected"
  let get (i : Nat) : Except String (Array Rat) := do
    let t ← st.getFloats (nd.input i)
    unless t.dims = [C] do throw s!"the input {nd.input i} has the shape {t.dims}, not {[C]}"
    return t.vals
  let g ← get 1
  let b ← get 2
  let mu ← get 3
  let var ← get 4
  let eps ← nd.float "epsilon" epsilonDefault
  unless var.all fun v => decide (0 < v + eps) do throw "a variance plus epsilon is not positive"
  let f := Array.zipWith (fun g v => g * invSqrt (v + eps)) g var
  let t := Array.zipWith (· - ·) b (Array.zipWith (· * ·) f mu)
  let cs := C :: rest.map fun _ => 1
  { st with approx := true }.emit (← nd.output)
    (.lin a { out := s, xs := s, ss := cs, s := f, ts := cs, t }) s

/-- Along one axis of an image of `n` entries, for a window of `k` entries `d` apart, moved by `s`:
the number of positions and the entries added before the image. `auto` is `auto_pad`, `pb` and `pe`
the explicit padding. -/
def axisWindow (auto : String) (ceil : Bool) (n k s d pb pe : Nat) : Except String (Nat × Nat) := do
  let len := (k - 1) * d + 1
  if auto = "NOTSET" ∨ auto = "" ∨ auto = "VALID" then
    unless len ≤ n + pb + pe do throw "the window is larger than the padded image"
    let room := n + pb + pe - len
    if ceil ∧ room % s ≠ 0 then throw "ceil_mode = 1 with a last window cut short is not supported"
    return (room / s + 1, pb)
  else if auto = "SAME_UPPER" ∨ auto = "SAME_LOWER" then
    unless d = 1 do throw s!"auto_pad = {auto} with a dilation is not supported (runtimes differ)"
    let out := (n + s - 1) / s
    let pad := (out - 1) * s + len - n
    return (out, if auto = "SAME_UPPER" then pad / 2 else pad - pad / 2)
  else throw s!"auto_pad = {auto} is not supported"

/-- The windows of a node over images of `H × W`, from its attributes. -/
def window (nd : Node) (H W kh kw : Nat) : Except String Win := do
  let [sh, sw] ← nd.nats "strides" 2 1 1 | throw "strides"
  let [dh, dw] ← nd.nats "dilations" 2 1 1 | throw "dilations"
  let [ph, pw, qh, qw] ← nd.nats "pads" 4 0 0 | throw "pads"
  let auto ← nd.string "auto_pad" "NOTSET"
  unless auto = "NOTSET" ∨ auto = "" ∨ [ph, pw, qh, qw].all (· == 0) do
    throw "pads and auto_pad together"
  let ceil := (← nd.int "ceil_mode" 0) ≠ 0
  let (oH, ph) ← axisWindow auto ceil H kh sh dh ph qh
  let (oW, pw) ← axisWindow auto ceil W kw sw dw pw qw
  return { H, W, oH, oW, kh, kw, sh, sw, dh, dw, ph, pw }

/-- The node, channels, rows and columns of a batch of one image. -/
def image (st : State) (name : String) : Except String (Nat × Nat × Nat × Nat) := do
  let (a, s) ← st.getNode name
  match s with
  | [1, C, H, W] => return (a, C, H, W)
  | _ => throw s!"an input of shape {s}; only one image, [1, C, H, W], is supported"

/-- `Conv`, in two dimensions, with a constant kernel. -/
def conv (st : State) (nd : Node) : Except String State := do
  nd.allow ["auto_pad", "dilations", "group", "kernel_shape", "pads", "strides"]
  nd.arity 2 3
  let (a, C, H, W) ← image st (nd.input 0)
  let K ← st.getFloats (nd.input 1)
  let [O, Ci, kh, kw] := K.dims | throw s!"a kernel of shape {K.dims}; [M, C, kH, kW] is expected"
  unless (← nd.nats "kernel_shape" 2 1 0) ∈ [[kh, kw], [0, 0]] do
    throw "kernel_shape is not the shape of the kernel"
  let g := (← nd.int "group" 1).toNat
  unless 0 < g ∧ Ci * g = C ∧ O % g = 0 do
    throw s!"{C} channels, {g} groups and a kernel of shape {K.dims} do not fit"
  let w ← window nd H W kh kw
  let b ← if (nd.input 2).isEmpty then pure #[] else do
    let t ← st.getFloats (nd.input 2)
    unless t.dims = [O] do throw s!"a bias of shape {t.dims}, not {[O]}"
    pure t.vals
  st.emit (← nd.output) (.conv a { w with C := Ci, O, Og := O / g, K := K.vals, b })
    [1, O, w.oH, w.oW]

/-- `MaxPool` and `AveragePool`, in two dimensions. An average is a convolution of each channel
with equal weights. -/
def pool2 (st : State) (nd : Node) : Except String State := do
  let mx := nd.op = "MaxPool"
  nd.allow (["auto_pad", "ceil_mode", "dilations", "kernel_shape", "pads", "strides"] ++
    if mx then ["storage_order"] else ["count_include_pad"])
  nd.arity 1 1
  let (a, C, H, W) ← image st (nd.input 0)
  let [kh, kw] ← nd.nats "kernel_shape" 2 1 0 | throw "kernel_shape"
  unless 0 < kh ∧ 0 < kw do throw "the attribute kernel_shape is missing"
  let w ← window nd H W kh kw
  let out ← nd.output
  let s := [1, C, w.oH, w.oW]
  if mx then
    unless (Array.range (w.oH * w.oW)).all fun r => (w.group r).size > 0 do
      throw "a window lies in the padding only"
    st.emit out (.pool a C w) s
  else
    let whole := (Array.range (w.oH * w.oW)).all fun r => (w.group r).size = kh * kw
    unless whole ∨ (← nd.int "count_include_pad" 0) ≠ 0 do
      throw "count_include_pad = 0 with windows over the padding is not supported"
    let K := Array.replicate (C * (kh * kw)) (1 / ((kh * kw : Nat) : Rat))
    st.emit out (.conv a { w with C := 1, O := C, Og := 1, K }) s

/-- `GlobalMaxPool` and `GlobalAveragePool`. -/
def poolAll (st : State) (nd : Node) : Except String State := do
  nd.allow []
  nd.arity 1 1
  let (a, s) ← st.getNode (nd.input 0)
  let 1 :: C :: rest := s | throw s!"an input of shape {s}; one image, [1, C, …], is expected"
  let n := card rest
  let w : Win := { H := n, W := 1, oH := 1, oW := 1, kh := n, kw := 1 }
  let o := 1 :: C :: rest.map fun _ => 1
  let out ← nd.output
  if nd.op = "GlobalMaxPool" then st.emit out (.pool a C w) o
  else
    let K := Array.replicate (C * n) (1 / (n : Rat))
    st.emit out (.conv a { w with C := 1, O := C, Og := 1, K }) o

/-- `Softmax` over all the entries: along the axis, or, before version 13, over the dimensions from
the axis on. The other dimensions must be 1. -/
def softmax (st : State) (nd : Node) : Except String State := do
  nd.allow ["axis"]
  nd.arity 1 1
  let (a, s) ← st.getNode (nd.input 0)
  let ax ← axisOf s.length (← nd.int "axis" (if st.opset < 13 then 1 else -1))
  let part := if st.opset < 13 then card (s.drop ax) else s.getD ax 0
  unless part = card s do
    throw s!"an input of shape {s} with axis {ax}: only over all the entries is it supported"
  st.emit (← nd.output) (.softmax a) s

/-- The slope of `LeakyRelu` by default, 0.01 as a binary32 number. -/
def alphaDefault : Rat := (Float.Binary.binary32.decode 0x3C23D70A).getD 0

/-- A function of each entry: `Relu`, `LeakyRelu`, `Sigmoid`, `Tanh`, `Neg`. -/
def pointwise (st : State) (nd : Node) : Except String State := do
  nd.allow (if nd.op = "LeakyRelu" then ["alpha"] else [])
  nd.arity 1 1
  let (a, s) ← st.getNode (nd.input 0)
  let op ← match nd.op with
    | "Relu" => pure (Op.relu a)
    | "Sigmoid" => pure (.sigmoid a)
    | "Tanh" => pure (.tanh a)
    | "Neg" => pure (.lin a { out := s, xs := s, s := #[-1] })
    | _ => pure (.leaky a (← nd.float "alpha" alphaDefault))
  st.emit (← nd.output) op s

/-- The shape that `Reshape` asks for: 0 keeps a dimension, −1 is what is left. -/
def reshaped (s : List Nat) (to : List Int) : Except String (List Nat) := do
  if (to.filter (· == -1)).length > 1 then throw "more than one dimension -1"
  if to.any (· < -1) then throw "a negative dimension"
  let known ← to.zipIdx.mapM fun (d, i) =>
    if d = 0 then
      match s[i]? with
      | some e => (return e : Except String Nat)
      | none => throw "a dimension 0 with nothing to copy"
    else return if d = -1 then 1 else d.toNat
  let n := card known
  unless n ≤ maxCard ∧ 0 < n ∧ card s % n = 0 do throw s!"{to} does not fit the shape {s}"
  let r := (known.zip to).map fun (e, d) => if d = -1 then card s / n else e
  unless card r = card s do throw s!"{to} does not fit the shape {s}"
  return r

/-- `Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`, `Identity`, `Dropout`: the same entries in the
same order, in another shape. -/
def reshape (st : State) (nd : Node) : Except String State := do
  let v ← st.get (nd.input 0)
  let s := match v with
    | .const t => t.dims
    | .node _ s => s
  let axes : Except String (Option (Array Int)) := do
    if st.opset < 13 then nd.allow ["axes"]; nd.arity 1 1; nd.intList "axes"
    else
      nd.allow []
      nd.arity 1 2
      if (nd.input 1).isEmpty then pure none else some <$> st.getInts (nd.input 1)
  let s' ← match nd.op with
    | "Reshape" => do
      nd.allow ["allowzero"]
      nd.arity 2 2
      unless (← nd.int "allowzero" 0) = 0 do throw "allowzero = 1 is not supported"
      reshaped s (← st.getInts (nd.input 1)).toList
    | "Flatten" => do
      nd.allow ["axis"]
      nd.arity 1 1
      let a ← nd.int "axis" 1
      let a := if a < 0 then a + s.length else a
      unless 0 ≤ a ∧ a ≤ s.length do throw s!"axis {a} of a tensor of rank {s.length}"
      pure [card (s.take a.toNat), card (s.drop a.toNat)]
    | "Squeeze" => do
      match ← axes with
      | none => pure (s.filter (· ≠ 1))
      | some as =>
        let as ← as.toList.mapM (axisOf s.length)
        unless as.all fun a => s.getD a 0 = 1 do throw "a dimension that is not 1"
        pure ((s.zipIdx.filter fun p => !as.contains p.2).map (·.1))
    | "Unsqueeze" => do
      let some as ← axes | throw "no axes"
      let r := s.length + as.size
      let as ← as.toList.mapM (axisOf r)
      unless (List.range r).all fun i => (as.filter (· == i)).length ≤ 1 do
        throw "an axis is given twice"
      let r := (List.range r).foldl (fun (p : List Nat × List Nat) i =>
        if as.contains i then (1 :: p.1, p.2) else (p.2.headD 1 :: p.1, p.2.tail)) ([], s)
      pure r.1.reverse
    | "Dropout" => do
      nd.allow ["ratio", "seed"]
      nd.arity 1 3
      unless (nd.input 2).isEmpty do
        unless (← st.getConst (nd.input 2)).vals.all (· = 0) do
          throw "training_mode = true is not supported"
      pure s
    | _ => do
      nd.allow []
      nd.arity 1 1
      pure s
  let some out := nd.outs.head? | throw "no output"
  st.define out <| match v with
    | .const t => .const { t with dims := s' }
    | .node i _ => .node i s'

/-- `Constant`. -/
def constant (st : State) (nd : Node) : Except String State := do
  let [(name, v)] := nd.attrs | throw "one attribute is expected"
  let t ← match name, v with
    | "value", .tensor t => pure t
    | "value_float", .float q => pure ⟨[], true, #[q]⟩
    | "value_floats", .floats qs => pure ⟨[qs.size], true, qs⟩
    | "value_int", .int i => pure ⟨[], false, #[(i : Rat)]⟩
    | "value_ints", .ints is => pure ⟨[is.size], false, is.map fun (i : Int) => (i : Rat)⟩
    | _, _ => throw s!"the attribute {name} is not supported"
  st.define (← nd.output) (.const t)

/-- The position `first + Σ i_a · step_a` in the input of entry `k` of an output with the dimensions
`d_a` and the steps `step_a`, given last dimension first. -/
def stepPos (first : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => first
  | (d, s) :: r, k => stepPos (first + k % d * s) r (k / d)

/-- The distance between neighbours along each dimension of a tensor of shape `s`. -/
def strides (s : List Nat) : List Nat := (List.range s.length).map fun a => card (s.drop (a + 1))

/-- `Transpose` and `Slice` (with positive steps) of a tensor that depends on the input. -/
def rearrange (st : State) (nd : Node) : Except String State := do
  let (a, s) ← st.getNode (nd.input 0)
  let r := s.length
  let str := strides s
  let (first, dims) ← if nd.op = "Transpose" then do
      nd.allow ["perm"]
      nd.arity 1 1
      let perm ← match ← nd.intList "perm" with
        | none => pure (List.range r).reverse
        | some p => p.toList.mapM fun (a : Int) =>
          if 0 ≤ a ∧ a < (r : Int) then (return a.toNat : Except String Nat)
            else throw "perm"
      unless perm.length = r ∧ (List.range r).all perm.contains do
        throw "perm is not a permutation of the axes"
      pure (0, perm.map fun a => (s.getD a 1, str.getD a 0))
    else do
      let (starts, ends, axes, steps) ← if st.opset < 10 then do
          nd.allow ["starts", "ends", "axes"]
          nd.arity 1 1
          let some b ← nd.intList "starts" | throw "no starts"
          let some e ← nd.intList "ends" | throw "no ends"
          pure (b, e, ← nd.intList "axes", none)
        else do
          nd.allow []
          nd.arity 3 5
          let opt (i : Nat) : Except String (Option (Array Int)) :=
            if (nd.input i).isEmpty then return none else some <$> st.getInts (nd.input i)
          pure (← st.getInts (nd.input 1), ← st.getInts (nd.input 2), ← opt 3, ← opt 4)
      let axes ← (axes.getD ((Array.range starts.size).map fun (i : Nat) => (i : Int))).toList.mapM
        (axisOf r)
      let steps := (steps.getD (Array.replicate starts.size 1)).toList
      unless starts.size = ends.size ∧ axes.length = starts.size ∧ steps.length = starts.size do
        throw "starts, ends, axes and steps of different lengths"
      unless (List.range r).all fun i => (axes.filter (· == i)).length ≤ 1 do
        throw "an axis is given twice"
      let mut first := 0
      let mut dims := s.zip str
      for a in axes, b in starts, e in ends, p in steps do
        unless 0 < p do throw "a step that is not positive is not supported"
        let n := s.getD a 0
        let clamp (v : Int) : Nat := min (if v < 0 then v + n else v).toNat n
        let b := clamp b
        let e := clamp e
        unless b < e do throw "an empty slice"
        let t := str.getD a 0
        first := first + b * t
        dims := dims.set a ((e - b + p.toNat - 1) / p.toNat, t * p.toNat)
      pure (first, dims)
  let out := dims.map (·.1)
  let rd := dims.reverse
  st.emit (← nd.output) (.pick a ((Array.range (card out)).map fun k => some (stepPos first rd k))
    #[]) out

/-- `Concat` of tensors and constants. -/
def concat (st : State) (nd : Node) : Except String State := do
  nd.allow ["axis"]
  let vs ← nd.ins.mapM st.get
  let shape : Val → List Nat
    | .const t => t.dims
    | .node _ s => s
  let some s0 := (vs.map shape).head? | throw "no input"
  let some (.int ax) := nd.attrs.lookup "axis" | throw "the attribute axis is missing"
  let ax ← axisOf s0.length ax
  unless vs.all fun v => (shape v).set ax 0 = s0.set ax 0 ∧ (shape v).length = s0.length do
    throw "the shapes of the inputs do not fit"
  let len := (vs.map fun v => (shape v).getD ax 0).sum
  let s := s0.set ax len
  unless card s ≤ maxCard do throw s!"the output has more than {maxCard} entries"
  let inner := card (s0.drop (ax + 1))
  -- where entry `k` is in an input of `d` entries along the axis, the first at `off`
  let at_ (off d k : Nat) : Option Nat :=
    let i := k / inner % len
    if off ≤ i ∧ i < off + d then
      some ((k / inner / len * d + (i - off)) * inner + k % inner)
    else none
  let mut t : Array Rat := Array.replicate (card s) 0
  let mut nodes : List (Nat × Nat × Nat) := []
  let mut off := 0
  for v in vs do
    let d := (shape v).getD ax 0
    match v with
    | .const c =>
      let off' := off
      unless c.float do throw "a constant that is not of a floating-point type"
      t := t.mapIdx fun k q => match at_ off' d k with
        | some j => c.vals.getD j 0
        | none => q
    | .node i _ => nodes := (i, off, d) :: nodes
    off := off + d
  let mut st := st
  let mut last : Option Nat := none
  for (i, o, d) in nodes.reverse do
    let ix := (Array.range (card s)).map (at_ o d)
    match last with
    | none =>
      let r := st.push (.pick i ix t)
      st := r.1
      last := some r.2
    | some j =>
      let r := st.push (.pick i ix #[])
      let r := r.1.push (.add j r.2)
      st := r.1
      last := some r.2
  let some i := last | throw "an operation on constants only is not supported"
  st.define (← nd.output) (.node i s)

/-- **One node of the graph.** An operator that is not here is refused by its name. -/
def step (st : State) (nd : Node) : Except String State :=
  let r := match nd.op with
    | "Gemm" => gemm st nd
    | "MatMul" => matMul st nd
    | "Add" | "Sub" | "Mul" | "Div" => arith st nd
    | "Conv" => conv st nd
    | "BatchNormalization" => batchNorm st nd
    | "MaxPool" | "AveragePool" => pool2 st nd
    | "GlobalMaxPool" | "GlobalAveragePool" => poolAll st nd
    | "Relu" | "LeakyRelu" | "Sigmoid" | "Tanh" | "Neg" => pointwise st nd
    | "Softmax" => softmax st nd
    | "Reshape" | "Flatten" | "Squeeze" | "Unsqueeze" | "Identity" | "Dropout" => reshape st nd
    | "Constant" => constant st nd
    | "Transpose" | "Slice" => rearrange st nd
    | "Concat" => concat st nd
    | _ => throw "the operator is not supported"
  r.mapError fun e => s!"operator {nd.op}, output {nd.outs.headD ""}: {e}"

/-! ### The file -/

/-- The oldest version of the operator set that is read: from it on, broadcasting is as in
`Onnx.bcast`. -/
def minOpset : Nat := 7

/-- The newest version of the operator set that is read: the newest one compared with the
specification of the operators taken. -/
def maxOpset : Nat := 28

/-- A network read from a file. -/
structure Net where
  /-- The version of the operator set. -/
  opset : Nat
  /-- The shapes of the inputs, in order. The input vector is all of them, one after the other. -/
  inputs : List (List Nat)
  /-- The operations. -/
  ops : Array Op
  /-- The outputs, in order: node and shape. -/
  outputs : List (Nat × List Nat)
  /-- Every tensor, by name. -/
  env : Std.HashMap String Val
  /-- `State.approx`. -/
  approx : Bool

/-- The shape of a `ValueInfoProto`, and its name; `none` for a dimension without a value. -/
def valueInfo (b : ByteArray) (f : Field) :
    Except String (String × Option (List (Option Nat))) := do
  let fs ← fields "input" [1, 2, 3, 4] b f.lo f.hi
  let name ← textOf "input" b fs 1
  let what := s!"input {name}"
  let some ty ← single what fs 2 2 | return (name, none)
  let ts ← fields what [1, 6] b ty.lo ty.hi
  let some tt ← single what ts 1 2 | throw s!"{what}: not a tensor"
  let tf ← fields what [1, 2] b tt.lo tt.hi
  let some sh ← single what tf 2 2 | return (name, none)
  let ds ← (many (← fields what [1] b sh.lo sh.hi) 1).toList.mapM fun d => do
    let df ← fields what [1, 2, 3] b d.lo d.hi
    match ← single what df 1 0 with
    | none => return none
    | some v =>
      if 0 < v.val ∧ v.val ≤ maxCard then return some v.val
      else throw s!"{what}: a dimension that is not between 1 and {maxCard}"
  return (name, some ds)

/-- The shape of an input from the file and from the property. Without a property that gives it, a
first dimension without a value (the batch) is 1, and any other is refused. -/
def inputShape (name : String) (file : Option (List (Option Nat))) (want : Option (List Nat)) :
    Except String (List Nat) := do
  let s ← match file, want with
    | some ds, none => ds.zipIdx.mapM fun (d, i) => match d with
      | some d => (return d : Except String Nat)
      | none => if i = 0 then return 1
          else throw s!"input {name}: dimension {i} has no value in the file"
    | some ds, some w =>
      if ds.length = w.length ∧ (ds.zip w).all fun p => p.1.getD p.2 = p.2 then pure w
      else throw s!"input {name}: the property gives the shape {w}, the file {ds.map (·.getD 0)} \
        (0: no value)"
    | none, some w => pure w
    | none, none => throw s!"input {name}: no shape in the file"
  if 0 < card s ∧ card s ≤ maxCard then return s else throw s!"input {name}: the shape {s}"

/-- The version of the standard operator set of a model. -/
def opsetOf (b : ByteArray) (fs : Array Field) : Except String Nat := do
  let mut found : Option Nat := none
  for f in many fs 8 do
    let os ← fields "opset_import" [1, 2] b f.lo f.hi
    if standard (← textOf "opset_import" b os 1) then
      let v := (← single "opset_import" os 2 0).elim 0 (·.val)
      unless found.getD v = v do throw "two versions of the standard operator set"
      found := some v
  let some v := found | throw "no version of the standard operator set"
  unless minOpset ≤ v ∧ v ≤ maxOpset do
    throw s!"version {v} of the operator set; {minOpset} to {maxOpset} are supported"
  return v

/-- The entries `off, …, off + n − 1` of the input. -/
def pickRange (off n : Nat) : Op := .pick 0 ((Array.range n).map fun k => some (off + k)) #[]

/-- **Read a network from the bytes of an ONNX file.** `want`: the shapes of its inputs, when a
property gives them. -/
def read (b : ByteArray) (want : Option (List (List Nat))) : Except String Net := do
  -- `ModelProto`, but `functions`; training information is not part of inference
  let mf ← fields "model" [1, 2, 3, 4, 5, 6, 7, 8, 14, 20, 26] b 0 b.size
  let opset ← opsetOf b mf
  let some g ← single "model" mf 7 2 | throw "model: no graph"
  -- `GraphProto`, but `sparse_initializer` and `quantization_annotation`
  let gf ← fields "graph" [1, 2, 5, 10, 11, 12, 13, 16] b g.lo g.hi
  let mut st : State := { opset }
  for f in many gf 5 do
    let (name, t) ← tensor b f.lo f.hi
    st ← (st.define name (.const t)).mapError ("initializers: " ++ ·)
  let infos ← (many gf 11).toList.mapM (valueInfo b)
  let infos := infos.filter fun i => !st.env.contains i.1
  if infos.isEmpty then throw "graph: no input"
  if let some w := want then
    unless w.length = infos.length do
      throw s!"graph: {infos.length} inputs, the property declares {w.length}"
  let shapes ← (infos.zipIdx).mapM fun ((name, file), i) =>
    inputShape name file (want.map (·.getD i []))
  let mut off := 0
  for (name, _) in infos, s in shapes do
    if shapes.length = 1 then st ← st.define name (.node 0 s)
    else
      st ← st.emit name (pickRange off (card s)) s
      off := off + card s
  for f in many gf 1 do
    unless f.wire = 2 do throw "graph: a node is not a message"
    st ← step st (← nodeOf b f.lo f.hi)
  let outputs ← (many gf 12).toList.mapM fun f => do
    let of ← fields "output" [1, 2, 3, 4] b f.lo f.hi
    (st.getNode (← textOf "output" b of 1)).mapError ("graph output: " ++ ·)
  if outputs.isEmpty then throw "graph: no output"
  return ⟨opset, shapes, st.ops, outputs, st.env, st.approx⟩

/-- Whether two operations are the same but for the values of their constants. -/
def sameOp : Op → Op → Bool
  | .gemm s p, .gemm t q =>
    s == t && [p.m, p.k, p.n] == [q.m, q.k, q.n] && p.tA == q.tA && p.tB == q.tB && p.cs == q.cs
  | .lin s p, .lin t q =>
    s == t && p.out == q.out && p.xs == q.xs && p.ss == q.ss && p.ts == q.ts
  | .conv s p, .conv t q => s == t && [p.H, p.W, p.oH, p.oW, p.kh, p.kw, p.sh, p.sw, p.dh, p.dw,
      p.ph, p.pw, p.C, p.O, p.Og] == [q.H, q.W, q.oH, q.oW, q.kh, q.kw, q.sh, q.sw, q.dh, q.dw,
      q.ph, q.pw, q.C, q.O, q.Og]
  | .pick s i _, .pick t j _ => s == t && i == j
  | .pool s c p, .pool t d q => s == t && c == d && [p.H, p.W, p.oH, p.oW, p.kh, p.kw, p.sh, p.sw,
      p.dh, p.dw, p.ph, p.pw] == [q.H, q.W, q.oH, q.oW, q.kh, q.kw, q.sh, q.sw, q.dh, q.dw, q.ph,
      q.pw]
  | .relu s, .relu t | .sigmoid s, .sigmoid t | .tanh s, .tanh t | .softmax s, .softmax t
  | .leaky s _, .leaky t _ => s == t
  | .add a b, .add c d => a == c && b == d
  | _, _ => false

/-- Whether two networks have the same operations on the same shapes, with other constants. -/
def Net.isomorphic (p q : Net) : Bool :=
  p.inputs == q.inputs && p.outputs == q.outputs && p.ops.size == q.ops.size &&
    (p.ops.zip q.ops).all fun r => sameOp r.1 r.2

end OnnxFile

end NeuralNet

end Englib
