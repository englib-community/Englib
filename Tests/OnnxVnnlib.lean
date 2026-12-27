/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetOnnxVnnlib.Meaning
import Englib.Core.NeuralNet.OnnxFile

/-!
# Tests: ONNX files and VNN-LIB queries (`onnx-vnnlib-proof`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`. The readers of the two files are tested here, not proved. The ONNX files are
made by a small writer of Protocol Buffers below.
-/

open Englib

namespace Englib.Tests.OnnxVnnlib

open NeuralNet NeuralNet.Onnx NeuralNet.OnnxFile Cert

/-! ### A writer of messages -/

/-- A variable-length integer. -/
partial def vint (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: vint (n / 128)
/-- A field with an integer. -/
def num (f n : Nat) : List UInt8 := vint (8 * f) ++ vint n
/-- A field with bytes. -/
def msg (f : Nat) (b : List UInt8) : List UInt8 := vint (8 * f + 2) ++ vint b.length ++ b
/-- A field with a text. -/
def str (f : Nat) (s : String) : List UInt8 := msg f s.toUTF8.toList
/-- `n` bytes, the least significant first. -/
def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256 ^ i % 256).toUInt8
/-- The bits of a small integer in binary32. -/
def bits (q : Int) : Nat :=
  if q = 0 then 0 else
    let e := q.natAbs.log2
    (if q < 0 then 2 ^ 31 else 0) + (127 + e) * 2 ^ 23 + (q.natAbs - 2 ^ e) * 2 ^ (23 - e)
#guard Float.Binary.binary32.decode (bits (-6)) == some (-6)
#guard Float.Binary.binary32.decode (bits 1) == some 1

/-- A tensor of binary32 numbers, in `raw_data`. -/
def floatT (name : String) (dims : List Nat) (vs : List Int) : List UInt8 :=
  dims.flatMap (num 1) ++ num 2 1 ++ str 8 name ++ msg 9 (vs.flatMap fun v => le 4 (bits v))
/-- A tensor of integers of 64 bits, in `int64_data`. -/
def intT (name : String) (vs : List Int) : List UInt8 :=
  num 1 vs.length ++ num 2 7 ++ str 8 name ++
    msg 7 (vs.flatMap fun v => vint (if v < 0 then (v + 2 ^ 64).toNat else v.toNat))
/-- An attribute with an integer. -/
def aInt (name : String) (v : Nat) : List UInt8 := msg 5 (str 1 name ++ num 3 v ++ num 20 2)
/-- An attribute with a list of integers. -/
def aInts (name : String) (vs : List Nat) : List UInt8 :=
  msg 5 (str 1 name ++ vs.flatMap (num 8) ++ num 20 7)
/-- An attribute with a number. -/
def aFloat (name : String) (v : Int) : List UInt8 :=
  msg 5 (str 1 name ++ vint (8 * 2 + 5) ++ le 4 (bits v) ++ num 20 1)
/-- A node. -/
def node (op : String) (ins : List String) (out : String) (attrs : List UInt8 := []) :
    List UInt8 := msg 1 (ins.flatMap (str 1) ++ str 2 out ++ str 4 op ++ attrs)
/-- The declaration of an input or an output; a dimension 0 has no value. -/
def info (f : Nat) (name : String) (s : List Nat) : List UInt8 :=
  msg f (str 1 name ++ msg 2 (msg 1 (num 1 1 ++ msg 2 (s.flatMap fun d =>
    msg 1 (if d = 0 then str 2 "N" else num 1 d)))))
/-- A model with one input `x` and one output `y`. -/
def model (s : List Nat) (graph : List UInt8) (opset : Nat := 13) : ByteArray :=
  ⟨(num 1 8 ++ msg 8 (num 2 opset) ++
    msg 7 (graph ++ info 11 "x" s ++ info 12 "y" [])).toArray⟩

/-- The output of the network of a file at an input, by going forward from a box that is a point
(exact for the operations used here). -/
def out (b : ByteArray) (x : Array Rat) : Option (List Nat × List Rat) := do
  let n ← (read b none).toOption
  let (i, s) ← n.outputs.head?
  let r := gBounds (n.ops.map Op.toG).toList x x
  if r.1 ∧ r.2.1 = r.2.2 ∧ i = n.ops.size then some (s, r.2.1.toList) else none
/-- The message of a refusal (empty if the file is read). -/
def why (b : ByteArray) : String := match read b none with | .ok _ => "" | .error e => e
/-- Whether the message `s` holds `part`. -/
def has (s part : String) : Bool := (s.splitOn part).length > 1

/-! ### Operators, by hand -/

-- Gemm: 2 [1 2] [1 2 3; 4 5 6] + 3 [1 0 -1] = [18 24 30] + [3 0 -3]
#guard out (model [1, 2] (msg 5 (floatT "B" [2, 3] [1, 2, 3, 4, 5, 6]) ++
  msg 5 (floatT "C" [3] [1, 0, -1]) ++
  node "Gemm" ["x", "B", "C"] "y" (aFloat "alpha" 2 ++ aFloat "beta" 3))) #[1, 2] ==
    some ([1, 3], [21, 24, 27])
-- both transposed: the input is a column, B' = [1 4; 2 5; 3 6]
#guard out (model [3, 1] (msg 5 (floatT "B" [2, 3] [1, 2, 3, 4, 5, 6]) ++
  node "Gemm" ["x", "B"] "y" (aInt "transA" 1 ++ aInt "transB" 1))) #[1, 0, 2] ==
    some ([1, 2], [7, 16])
-- MatMul keeps the leading dimensions; a vector on the right removes the last one
#guard out (model [2, 2] (msg 5 (floatT "B" [2, 2] [1, 2, 3, 4]) ++
  node "MatMul" ["x", "B"] "y")) #[1, 1, 0, 1] == some ([2, 2], [4, 6, 3, 4])
#guard out (model [2, 2] (msg 5 (floatT "B" [2] [1, 2]) ++
  node "MatMul" ["x", "B"] "y")) #[1, 1, 0, 1] == some ([2], [3, 2])
#guard out (model [2] (msg 5 (floatT "A" [2, 2] [1, 2, 3, 4]) ++
  node "MatMul" ["A", "x"] "y")) #[1, 1] == some ([2], [3, 7])
-- Conv: a cross-correlation; the kernel [1 2] over [1 2 3 4], one column added on the left
#guard out (model [0, 1, 1, 4] (msg 5 (floatT "K" [1, 1, 1, 2] [1, 2]) ++
  node "Conv" ["x", "K"] "y" (aInts "pads" [0, 1, 0, 0]))) #[1, 2, 3, 4] ==
    some ([1, 1, 1, 4], [2, 5, 8, 11])
-- with a dilation of 2 and a step of 2, two groups and a bias
#guard out (model [1, 2, 1, 3] (msg 5 (floatT "K" [2, 1, 1, 2] [1, 10, 2, 20]) ++
  msg 5 (floatT "b" [2] [100, 200]) ++ node "Conv" ["x", "K", "b"] "y"
    (aInts "dilations" [1, 2] ++ aInts "strides" [1, 2] ++ aInt "group" 2)))
    #[1, 2, 3, 4, 5, 6] == some ([1, 2, 1, 1], [131, 328])
-- MaxPool never sees its padding, even when every entry is below 0
#guard out (model [1, 1, 1, 3] (node "MaxPool" ["x"] "y"
  (aInts "kernel_shape" [1, 2] ++ aInts "pads" [0, 1, 0, 1]))) #[-3, -1, -2] ==
    some ([1, 1, 1, 4], [-3, -1, -1, -2])
#guard out (model [1, 2, 2] (node "GlobalMaxPool" ["x"] "y")) #[1, 2, 4, 3] ==
  some ([1, 2, 1], [2, 4])
#guard out (model [1, 1, 2, 2] (node "GlobalAveragePool" ["x"] "y")) #[1, 2, 4, 5] ==
  some ([1, 1, 1, 1], [3])
-- broadcasting: a column and a row, a constant minus a tensor, two tensors
#guard out (model [2, 2] (msg 5 (floatT "c" [2, 1] [10, 20]) ++
  node "Add" ["x", "c"] "y")) #[1, 2, 3, 4] == some ([2, 2], [11, 12, 23, 24])
#guard out (model [2, 2] (msg 5 (floatT "c" [2] [10, 20]) ++
  node "Sub" ["c", "x"] "y")) #[1, 2, 3, 4] == some ([2, 2], [9, 18, 7, 16])
#guard out (model [2, 1] (node "Relu" ["x"] "r" ++ msg 5 (intT "s" [1, 2]) ++
  node "Reshape" ["r", "s"] "t" ++ node "Sub" ["x", "t"] "y")) #[-1, 5] ==
    some ([2, 2], [-1, -6, 5, 0])
#guard out (model [3] (msg 5 (floatT "c" [] [4]) ++ node "Div" ["x", "c"] "y")) #[1, 2, 4] ==
  some ([3], [1 / 4, 1 / 2, 1])
-- shapes: 0 keeps a dimension and -1 takes what is left
#guard out (model [2, 3] (msg 5 (intT "s" [0, 1, -1]) ++ node "Reshape" ["x", "s"] "y"))
  #[1, 2, 3, 4, 5, 6] == some ([2, 1, 3], [1, 2, 3, 4, 5, 6])
#guard out (model [2, 3] (node "Transpose" ["x"] "y")) #[1, 2, 3, 4, 5, 6] ==
  some ([3, 2], [1, 4, 2, 5, 3, 6])
#guard out (model [2, 3] (msg 5 (intT "b" [-2]) ++ msg 5 (intT "e" [1000]) ++
  msg 5 (intT "a" [-1]) ++ node "Slice" ["x", "b", "e", "a"] "y")) #[1, 2, 3, 4, 5, 6] ==
    some ([2, 2], [2, 3, 5, 6])
#guard out (model [2, 1] (msg 5 (floatT "c" [2, 2] [7, 8, 9, 10]) ++
  node "Concat" ["c", "x", "x"] "y" (aInt "axis" 1))) #[1, 2] ==
    some ([2, 4], [7, 8, 1, 1, 9, 10, 2, 2])
-- LeakyRelu has the slope 0.01 of binary32 by default, which is not 1/100
#guard out (model [1] (node "LeakyRelu" ["x"] "y")) #[-1] == some ([1], [-(5368709 / 2 ^ 29)])
-- a batch normalisation with var + epsilon = 4: the factor 1/2 is exact
#guard out (model [1, 2] (msg 5 (floatT "g" [2] [2, 4]) ++ msg 5 (floatT "b" [2] [1, 0]) ++
  msg 5 (floatT "m" [2] [1, 1]) ++ msg 5 (floatT "v" [2] [3, 3]) ++
  node "BatchNormalization" ["x", "g", "b", "m", "v"] "y" (aFloat "epsilon" 1))) #[3, 0] ==
    some ([1, 2], [3, -2])

/-! ### What is refused -/

/-- A model of one node. -/
def one (op : String) (attrs : List UInt8 := []) (opset : Nat := 13) : ByteArray :=
  model [1, 1, 2, 2] (node op ["x"] "y" attrs) opset
#guard why (one "Relu") == ""
#guard has (why (one "Erf")) "operator Erf, output y: the operator is not supported"
#guard has (why (one "Relu" (aInt "consumed_inputs" 1))) "attribute consumed_inputs"
#guard has (why (one "MaxPool" (aInts "kernel_shape" [2, 2] ++ aInts "strides" [0, 1])))
  "the attribute strides has a value below 1"
#guard has (why (one "MaxPool" (aInts "kernel_shape" [1, 1] ++ aInts "strides" [2, 2] ++
  aInt "ceil_mode" 1))) "ceil_mode"
#guard has (why (one "AveragePool" (aInts "kernel_shape" [2, 2] ++ aInts "pads" [1, 1, 1, 1])))
  "count_include_pad"
#guard has (why (one "Softmax")) "only over all the entries"
#guard has (why (one "Relu" (opset := 6))) "version 6 of the operator set"
#guard has (why (one "Relu" (opset := 99))) "version 99 of the operator set"
#guard has (why (model [1, 2] (node "Mul" ["x", "x"] "y"))) "product or the quotient"
#guard has (why (model [2, 0] (node "Relu" ["x"] "y"))) "dimension 1 has no value"
#guard has (why (model [1] (node "Relu" ["z"] "y" ++ node "Relu" ["x"] "z")))
  "z is not computed before it"
#guard has (why (model [1] (node "Relu" ["x"] "y" ++ node "Relu" ["x"] "y"))) "given twice"
-- a tensor with too few bytes, with a NaN, or in another file
#guard has (why (model [1] (msg 5 (floatT "c" [2] [1]) ++ node "Add" ["x", "c"] "y")))
  "4 bytes for 2 entries"
#guard has (why (model [1] (msg 5 (num 1 1 ++ num 2 1 ++ str 8 "c" ++ msg 9 (le 4 0x7FC00000)) ++
  node "Add" ["x", "c"] "y"))) "an infinity or a NaN"
#guard has (why (model [1] (msg 5 (floatT "c" [1] [1] ++ num 14 1) ++ node "Add" ["x", "c"] "y")))
  "another file"
-- a field that is not known: here a sparse initializer
#guard has (why (model [1] (node "Relu" ["x"] "y" ++ msg 15 []))) "graph: field 15"
-- a file cut anywhere is refused, and so is a length beyond the end
#guard (List.range (one "Relu").size).all fun k => why ((one "Relu").extract 0 k) != ""
#guard has (why ⟨#[0x3A, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]⟩) "longer than its message"
#guard has (why ⟨(List.replicate 12 (0xFF : UInt8)).toArray⟩) "more than 10 bytes"
#guard why ⟨#[]⟩ != ""

/-- `floats` gives the value of the bytes, by its theorem. -/
example {b : ByteArray} {v : Array ℚ} (h : floats .binary32 b 0 4 2 = some v) :
    Float.Binary.binary32.decode (leNat b 4 4) = some (at0 v 1) :=
  (floats_spec h).2 1 (by norm_num)

/-! ### Queries -/

/-- The message of a refusal of a query (empty if it is read). -/
def whyQ (t : String) : String := match readQuery t with | .ok _ => "" | .error e => e
/-- Two networks. -/
def nets : String := "; [ in a comment\n(vnnlib-version <2.0>)\n(declare-network f\n\
  (declare-input A real [1, 2])\n(declare-hidden H real [2] \"h\")\n(declare-output B real []))\n\
  (declare-network g (equal-to f)\n(declare-input C real [1,2]) (declare-output D real []))\n"
/-- The number of inputs and values, and the assertion as a text. -/
def readOne (f : String) : Option (Nat × Nat × String) := do
  let q ← (readQuery (nets ++ "(assert " ++ f ++ ")")).toOption
  let [(_, a)] := q.asserts | none
  return (q.n, q.m, toString (repr a))
-- the inputs of both networks, then the inner tensors and the outputs, network by network
#guard readOne "(<= C[0,1] D)" == some (4, 4, toString (repr (Vnnlib.Formula.le (.inp 3) (.out 3))))
#guard readOne "(<= H [ 1 ] B)" ==
  some (4, 4, toString (repr (Vnnlib.Formula.le (.out 1) (.out 2))))
#guard has (whyQ (nets ++ "(assert (= B 1))")) "= is not taken"
#guard has (whyQ (nets ++ "(assert (<= A[0,2] 1))")) "line 9: a number or a declared variable"
#guard has (whyQ (nets ++ "(assert (<= A[0] 1))")) "a declared variable"
#guard has (whyQ (nets ++ "(assert (<= A[0,1 1))")) "'(' within" ||
  has (whyQ (nets ++ "(assert (<= A[0,1 1))")) "within square brackets"
#guard has (whyQ (nets ++ "(declare-network h (equal-to g)
  (declare-input X real [1]) (declare-output Y real [1]))")) "itself declared equal"
#guard has (whyQ (nets ++ "(declare-network h (declare-input A real [1])
  (declare-output Y real [1]))")) "A is declared twice"
#guard has (whyQ (nets ++ "(declare-network h (declare-input X int8 [1])
  (declare-output Y real [1]))")) "int8"
#guard has (whyQ (nets ++ "(declare-network h (declare-input X float32 [1])
  (declare-output Y real [1]))")) "one type everywhere"
#guard has (whyQ "(vnnlib-version <3.0>)") "only version <2.0>"
#guard ((readQuery "(vnnlib-version <2.0>) (declare-network f (declare-input X float32 [1])
  (declare-output Y float32 [1]))").toOption.map (·.real)) == some false

/-! ### Files together -/

/-- The network `y = max(0, x) - max(0, x - 1)`, from two numbers `[x, _]` (the second is not
read). -/
def clip : ByteArray := model [1, 2] (msg 5 (floatT "W" [2, 2] [1, 1, 0, 0]) ++
  msg 5 (floatT "b" [2] [0, -1]) ++ node "Gemm" ["x", "W", "b"] "h" ++ node "Relu" ["h"] "r" ++
  msg 5 (floatT "V" [2, 1] [1, -1]) ++ node "MatMul" ["r", "V"] "y")
/-- A query of version 1 on it: the assertions `a` on the box `[0, 2]²`. -/
def query (a : String) : String :=
  "(declare-const X_0 Real)(declare-const X_1 Real)(declare-const Y_0 Real)
  (assert (and (<= 0 X_0) (<= X_0 2)))(assert (and (<= 0 X_1) (<= X_1 2)))" ++ a
/-- The verdict of a certificate: the number of disjuncts, or the message. -/
def verdict (files : List (Option String × ByteArray)) (text : String)
    (proofs : Array (Array GraphStepLit)) (twins : Option (Array (Array Nat)) := none) : String :=
  match verifyOnnxVnnlib ⟨"onnx-vnnlib-proof", (files.map fun f => ⟨f.1, ⟨f.2⟩⟩).toArray, ⟨text⟩,
    proofs, twins, none⟩ with
  | .ok V => s!"unsat {V.proofs.length}"
  | .error e => e
/-- The leaf with the checker's own slopes. -/
def leaf : GraphStepLit := { backward := some #[{}] }
/-- The ranges, for the subtree. -/
def ranges : GraphStepLit := { ranges := some true }
/-- A leaf with weights of the two claims. -/
def weigh (a b : Int) : GraphStepLit :=
  { backward := some #[{ weights := some #[⟨a, 1⟩, ⟨b, 1⟩] }] }
/-- The split of input `j` at 1. -/
def cut (j : Nat) : GraphStepLit := { split := some #[0, j], value := some ⟨1, 1⟩ }

/-- The proof by the cases `x ≤ 1` and `x ≥ 1`. -/
def halves : Array (Array GraphStepLit) := #[#[cut 0, ranges, leaf, ranges, leaf]]
-- y ≤ 1 holds, by the cases x ≤ 1 and x ≥ 1; y ≥ 1 does not fail everywhere
#guard verdict [(none, clip)] (query "(assert (>= Y_0 1.01))") halves ==
  "unsat 1"
#guard has (verdict [(none, clip)] (query "(assert (>= Y_0 1))") halves)
  "not proved: disjunct 0"
#guard has (verdict [(none, clip)] (query "(assert (>= Y_0 1.01))") #[#[]]) "box of disjunct 0"
#guard has (verdict [(none, clip)] (query "(assert (>= Y_0 1.01))") #[]) "one per disjunct"
#guard has (verdict [(none, clip)] (query "(assert (>= (* X_0 X_1) 1))") #[]) "not linear"
#guard has (verdict [(none, clip)] "(declare-const X_0 Real)(declare-const Y_0 Real)" #[])
  "1 inputs are declared and the network has 2"
#guard has (verdict [(none, clip)] "(declare-const X_0 Real)(declare-const X_1 Real)
  (declare-const Y_0 Real)(assert (<= X_0 1))" #[#[leaf]]) "input entry 0 has no lower bound"
-- a disjunct with an empty box needs no proof
#guard verdict [(none, clip)] (query "(assert (or (<= X_0 -1) (>= X_1 3)))") #[#[], #[]] ==
  "unsat 2"

/-- Two copies of the network, on inputs `U` and `V`. -/
def twice (how a : String) : String :=
  "(vnnlib-version <2.0>)(declare-network f (declare-input U real [1,2])
  (declare-hidden R real [1,2] \"r\") (declare-output P real [1,1]))
  (declare-network g (" ++ how ++ " f) (declare-input V real [1,2]) (declare-output Q real [1,1]))
  (assert (and (<= 0 U[0,0]) (<= V[0,0] 2)))(assert (== U[0,1] V[0,1]))
  (assert (and (<= 0 U[0,1]) (<= V[0,1] 2)))(assert (>= V[0,0] U[0,0]))" ++ a
/-- The same operations with other weights, `y = max(0, x) - max(0, x + 1)`. -/
def other : ByteArray := model [1, 2] (msg 5 (floatT "W" [2, 2] [1, 1, 0, 0]) ++
  msg 5 (floatT "b" [2] [0, 1]) ++ node "Gemm" ["x", "W", "b"] "h" ++ node "Relu" ["h"] "r" ++
  msg 5 (floatT "V" [2, 1] [1, -1]) ++ node "MatMul" ["r", "V"] "y")
/-- The networks of `twice`. -/
def two (g : ByteArray) : List (Option String × ByteArray) := [(some "f", clip), (some "g", g)]
/-- The splits of the two inputs at 1. The weight of the first claim, `V < U`, says where the
assertion `V ≥ U` is used. -/
def full : Array GraphStepLit :=
  #[cut 0, cut 2, ranges, weigh 1 1, ranges, weigh 0 1,
    cut 2, ranges, weigh 1 1, ranges, weigh 0 1]
-- a greater input gives no smaller output: U and V are entries 0 to 1 and 2 to 3 of the inputs
#guard verdict (two clip) (twice "equal-to" "(assert (< Q[0,0] (- P[0,0] 0.01)))") #[full] ==
  "unsat 1"
#guard has (verdict (two other) (twice "equal-to" "(assert (< Q[0,0] P[0,0]))") #[full])
  "not the same file as f"
#guard has (verdict (two other) (twice "isomorphic-to" "(assert (< Q[0,0] P[0,0]))") #[full])
  "not proved: disjunct 0"
#guard has (verdict (two (one "Relu")) (twice "isomorphic-to" "") #[full]) "network g: input x"
#guard has (verdict [(some "f", clip)] (twice "equal-to" "") #[full]) "2 are declared"
#guard has (verdict [(some "f", clip), (some "h", clip)] (twice "equal-to" "") #[full])
  "one file named g"
-- one network twice, on the same input: the outputs are equal, which the differences show at once
#guard [none, some #[#[1, 5, 4]]].map (fun t => verdict (two clip) (twice "equal-to"
    "(assert (== U[0,0] V[0,0]))(assert (< Q[0,0] (- P[0,0] 0.01)))") #[#[ranges, leaf]] t ==
  "unsat 1") == [false, true]
-- twins that do not exist
#guard ["give [first", "must exist", "must exist"] ==
  [#[1, 5], #[5, 1, 4], #[1, 5, 90]].map fun t =>
  let e := verdict (two clip) (twice "equal-to" "(assert (< Q[0,0] P[0,0]))") #[full] (some #[t])
  if has e "give [first" then "give [first" else if has e "must exist" then "must exist" else e
-- the inner tensor: P = R[0,0] - R[0,1]
#guard verdict (two clip) (twice "equal-to"
  "(assert (!= P[0,0] (- R[0,0] R[0,1])))") #[#[weigh 0 1], #[weigh 0 1]] == "unsat 2"

end Englib.Tests.OnnxVnnlib
