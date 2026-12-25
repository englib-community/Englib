/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.NeuralNet.GraphFloat
import Englib.Cert.Core.NeuralNetGraphFloat

/-!
# Tests: network graphs run in floating point (`net-graph-float-bounds`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests.NetGraphFloat

open NeuralNet

/-- Everything in `binary16`. -/
def P16 : Prec := Prec.uniform Englib.Float.Fmt.binary16

/-- No library accuracy declared. -/
def L0 : Lib := Lib.undeclared

/-- `binary32` sums, exact products, outputs rounded to `binary16`. -/
def Pmix : Prec := ⟨none, Englib.Float.Fmt.binary32, some Englib.Float.Fmt.binary16⟩

/- A sum of three inputs, each exactly 1: 3 in exact arithmetic. The exact claim [3, 3] holds
for `net-graph-bounds` but is **refused** in floating point, where the rounding must be left
room for; [2.99, 3.01] passes. -/
def sum3 : List GOp := [.affine 0 #[#[(0, 1), (1, 1), (2, 1)]] #[0]]
#guard decide (Cert.GraphNetCheck sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [3] [3])
#guard !decide (Cert.GraphFloatCheck P16 L0 sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [3] [3])
#guard decide (Cert.GraphFloatCheck P16 L0 sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [299 / 100]
  [301 / 100])
#guard decide (Cert.GraphFloatCheck Pmix L0 sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [299 / 100]
  [301 / 100])

/- A residual sum `x + x` on [1, 1]: one rounding, so [2, 2] is refused, [1.999, 2.001] is
not. -/
#guard !decide (Cert.GraphFloatCheck P16 L0 [.add 0 0] [1] [1] [1] [2] [2])
#guard decide (Cert.GraphFloatCheck P16 L0 [.add 0 0] [1] [1] [1] [1999 / 1000] [2001 / 1000])

/- ReLU and max pooling are exact: the exact bounds pass in floating point. -/
#guard decide (Cert.GraphFloatCheck P16 L0 [.relu 0, .maxpool 1 #[#[0, 1]]] [-1, 2] [3, 5] [1, 1]
  [2] [5])

/- The leaky ReLU: slopes 0 and 1 are exact, other slopes round their product (and both ends
of the box are widened by the bound `u |a lo| + η` on its error). -/
#guard leakyLoF P16 0 (-2) 3 = leakyLo 0 (-2) 3
#guard leakyHiF P16 1 (-2) 3 = leakyHi 1 (-2) 3
#guard leakyLoF P16 (1 / 10) (-2) 3 < leakyLo (1 / 10) (-2) 3
#guard decide (Cert.GraphFloatCheck P16 L0 [.leaky 0 0] [-2] [3] [1] [0] [3])
#guard !decide (Cert.GraphFloatCheck P16 L0 [.leaky 0 (1 / 10)] [-2] [3] [1] [-1 / 5] [3])
#guard decide (Cert.GraphFloatCheck P16 L0 [.leaky 0 (1 / 10)] [-2] [3] [1] [-201 / 1000]
  [3001 / 1000])
/- With `output`, the product may be rounded in `format` then in `output` (a library computing
in `binary32` and storing in `binary16`): the error bound covers both roundings. -/
#guard leakyLoF Pmix (1 / 10) (-2) 3 < leakyLoF P16 (1 / 10) (-2) 3
#guard decide (Cert.GraphFloatCheck Pmix L0 [.leaky 0 (1 / 10)] [-2] [3] [1] [-201 / 1000]
  [3001 / 1000])
/- With no input below 0, nothing is rounded: the exact bounds pass. -/
#guard decide (Cert.GraphFloatCheck P16 L0 [.leaky 0 (1 / 10)] [1] [3] [1] [1] [3])

/- Without a declared library accuracy, the sigmoid, tanh and softmax are **refused**: no
floating-point model. -/
#guard !decide (Cert.GraphFloatCheck P16 L0 [.sigmoid 0] [0] [1] [1] [0] [1])
#guard !decide (Cert.GraphFloatCheck P16 L0 [.tanh 0] [0] [1] [1] [-1] [1])
#guard !decide (Cert.GraphFloatCheck P16 L0 [.softmax 0] [0, 0] [1, 1] [1, 1] [0, 0] [1, 1])

/- Overflow: 70000 is above the largest `binary16` number 65504, so even a wide claim is
refused; in `binary32` it passes. -/
#guard !decide (Cert.GraphFloatCheck P16 L0 [.affine 0 #[#[(0, 1)]] #[0]] [0] [70000] [1] [-10 ^ 6]
  [10 ^ 6])
#guard decide (Cert.GraphFloatCheck (Prec.uniform Englib.Float.Fmt.binary32) L0
  [.affine 0 #[#[(0, 1)]] #[0]] [0] [70000] [1] [-10 ^ 6] [10 ^ 6])

/-- Everything in `binary32`. -/
def P32 : Prec := Prec.uniform Englib.Float.Fmt.binary32

/-- A correctly rounded exponential (1 unit roundoff), the softmax subtracting the largest
input. -/
def Lexp : Lib := { exp := some 1 }

/-- An exponential declared far less accurate: `2^20` unit roundoffs of `binary32`, a relative
error of about 6 %. -/
def Lpoor : Lib := { exp := some (2 ^ 20) }

/- **With a declared accuracy, the sigmoid is accepted**: through the exponential, `σ` over
[0, 1] lies in [1/2, 0.7311], widened by the declared error and the roundings. -/
#guard decide (Cert.GraphFloatCheck P32 Lexp [.sigmoid 0] [0] [1] [1] [49 / 100] [74 / 100])
/- The exact lower bound 1/2 is too tight in floating point: refused. -/
#guard !decide (Cert.GraphFloatCheck P32 Lexp [.sigmoid 0] [0] [1] [1] [1 / 2] [74 / 100])
/- **A bound too tight for the declared accuracy is refused**: with the poor exponential, the
same claim fails, and a wider one passes. -/
#guard !decide (Cert.GraphFloatCheck P32 Lpoor [.sigmoid 0] [0] [1] [1] [49 / 100] [74 / 100])
#guard decide (Cert.GraphFloatCheck P32 Lpoor [.sigmoid 0] [0] [1] [1] [45 / 100] [77 / 100])
/- A library sigmoid of declared accuracy, used instead of the exponential. -/
#guard decide (Cert.GraphFloatCheck P32 { sigmoid := some 4 } [.sigmoid 0] [0] [1] [1]
  [49 / 100] [74 / 100])
/- The exponential overflows `binary16` (`e^20` is above 65504): refused, even with a wide
claim. -/
#guard !decide (Cert.GraphFloatCheck P16 Lexp [.sigmoid 0] [-20] [20] [1] [-1] [2])
/- tanh needs the library's tanh: the exponential alone does not do. -/
#guard !decide (Cert.GraphFloatCheck P32 Lexp [.tanh 0] [-1] [1] [1] [-1] [1])
#guard decide (Cert.GraphFloatCheck P32 { tanh := some 4 } [.tanh 0] [-1] [1] [1]
  [-7616 / 10000] [7616 / 10000])
#guard !decide (Cert.GraphFloatCheck P32 { tanh := some 4 } [.tanh 0] [-1] [1] [1]
  [-7615 / 10000] [7615 / 10000])

/- **The softmax**: over [0, 1]², each entry in [0.2689, 0.7311] widened; its outputs lie
within [0, 1] widened by the roundings, with or without subtracting the largest input. -/
#guard decide (Cert.GraphFloatCheck P32 Lexp [.softmax 0] [0, 0] [1, 1] [1, 1] [0, 0] [1, 1])
#guard decide (Cert.GraphFloatCheck P32 Lexp [.softmax 0] [0, 0] [1, 1] [1, 1]
  [2689 / 10000, 2689 / 10000] [7311 / 10000, 7311 / 10000])
#guard decide (Cert.GraphFloatCheck P32 { Lexp with shift := false } [.softmax 0] [0, 0] [1, 1]
  [1, 1] [2689 / 10000, 2689 / 10000] [7311 / 10000, 7311 / 10000])
#guard !decide (Cert.GraphFloatCheck P32 Lpoor [.softmax 0] [0, 0] [1, 1] [1, 1]
  [2689 / 10000, 2689 / 10000] [7311 / 10000, 7311 / 10000])
/- A wide box in `binary16`: the exponentials of the smaller inputs may vanish, but the largest
input less itself is 0, whose exponential is about 1, so the sum stays away from 0 and the
outputs within [0, 1] widened. -/
#guard decide (Cert.GraphFloatCheck P16 Lexp [.softmax 0] [0, 0] [30, 30] [1, 1]
  [-1 / 1000, -1 / 1000] [102 / 100, 102 / 100])
/- Without subtracting the largest input, `e^30` overflows `binary16`: refused. -/
#guard !decide (Cert.GraphFloatCheck P16 { Lexp with shift := false } [.softmax 0] [0, 0]
  [30, 30] [1, 1] [-1, -1] [2, 2])
/- One entry: the output is about 1. -/
#guard decide (Cert.GraphFloatCheck P32 Lexp [.softmax 0] [5] [6] [1] [99 / 100] [101 / 100])

/-- The verdict of a certificate: `ok` or the error message. -/
def verdict (s : String) : String :=
  match Cert.verifyGraphFloatJson s with
  | .ok _ => "ok"
  | .error e => e

/- JSON: a small residual graph in `binary16`, accepted; the same with a sigmoid, refused with
its reason. -/
#guard verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary16\",
  \"nodes\": [{\"op\": \"dense\", \"weights\": [[1, 1], [1, -1]], \"bias\": [0, 0]},
    {\"op\": \"relu\"}, {\"op\": \"add\", \"inputs\": [0, 2]}],
  \"inputLow\": [0, 0], \"inputHigh\": [1, 1],
  \"outputLow\": [\"-1/100\", \"-1/100\"], \"outputHigh\": [\"301/100\", \"201/100\"]}" = "ok"
#guard (verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary32\",
  \"nodes\": [{\"op\": \"sigmoid\"}], \"inputLow\": [0], \"inputHigh\": [1],
  \"outputLow\": [0], \"outputHigh\": [1]}").startsWith "nodes[0].op: \"sigmoid\" is refused"
/- With the library's exponential declared, the sigmoid is accepted. -/
#guard verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary32\",
  \"library\": {\"exp\": 1}, \"nodes\": [{\"op\": \"sigmoid\"}], \"inputLow\": [0],
  \"inputHigh\": [1], \"outputLow\": [\"49/100\"], \"outputHigh\": [\"74/100\"]}" = "ok"
/- The library's tanh is not declared: tanh is refused with its reason. -/
#guard (verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary32\",
  \"library\": {\"exp\": 1}, \"nodes\": [{\"op\": \"tanh\"}], \"inputLow\": [0],
  \"inputHigh\": [1], \"outputLow\": [-1], \"outputHigh\": [1]}").startsWith
  "nodes[0].op: \"tanh\" is refused"
/- A declared accuracy below 0 is refused. -/
#guard (verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary32\",
  \"library\": {\"exp\": -1}, \"nodes\": [{\"op\": \"sigmoid\"}], \"inputLow\": [0],
  \"inputHigh\": [1], \"outputLow\": [0], \"outputHigh\": [1]}").startsWith "library.exp:"
/- A declared accuracy of 0 is refused too: no library gives the exact value of `e^x`, so the
model would have no run and the claim would say nothing. -/
#guard (verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary32\",
  \"library\": {\"exp\": 0}, \"nodes\": [{\"op\": \"sigmoid\"}], \"inputLow\": [0],
  \"inputHigh\": [1], \"outputLow\": [0], \"outputHigh\": [1]}").startsWith "library.exp:"
/- A small classifier ending with a softmax in `binary32` (the example
`valid_net_graph_float_bounds_softmax_binary32.json`): accepted with an exponential of 4 unit
roundoffs; the same claim with `2^20` unit roundoffs is refused
(`invalid_net_graph_float_bounds_softmax_poor_exp.json`). -/
/-- A small MLP classifier with a softmax, its claimed probabilities, and the declared
accuracy `lib` of the exponential, as JSON. -/
def mlp (lib : String) : String :=
  "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary32\", \"library\": {\"exp\": " ++
    lib ++ "}, \"nodes\": [{\"op\": \"dense\", \"weights\": [[-0.25, -0.9375, 0.0625, 1.0625], \
    [-1.3125, -1.25, 0.625, -1.125], [-0.0625, 0.8125, -1.3125, 0.5], \
    [-0.6875, -1.375, -1.1875, 0.1875], [0.125, -1.25, -0.5625, -1.1875], \
    [0.6875, 0.1875, -1.3125, 0.75], [-1.0625, -0.625, 1, 1], [0.8125, -1.3125, 0.75, 0.8125]], \
    \"bias\": [0.015625, -0.328125, -0.15625, -0.34375, 0.171875, -0.25, -0.09375, 0.03125]}, \
    {\"op\": \"relu\"}, {\"op\": \"dense\", \"weights\": \
    [[-0.9375, 0.625, -1.0625, 0.75, -0.3125, 0.6875, 1.1875, -0.8125], \
    [-1.125, 0.8125, 0.75, 1, -0.75, -0.0625, -1.125, 0.6875], \
    [1.3125, -1.25, 0.75, -1.3125, 0.9375, -0.6875, 0.4375, 1.1875]], \
    \"bias\": [0.15625, 0.046875, -0.0625]}, {\"op\": \"softmax\"}], \
    \"inputLow\": [0.74, 0.3025, 0.5525, 0.1775], \"inputHigh\": [0.76, 0.3225, 0.5725, 0.1975], \
    \"outputLow\": [0.1138, 0.3544, 0.4618], \"outputHigh\": [0.1426, 0.4107, 0.5189]}"
#guard verdict (mlp "4") = "ok"
#guard (verdict (mlp "1048576")).startsWith "outputLow[0]:"
#guard (verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary17\",
  \"nodes\": [{\"op\": \"relu\"}], \"inputLow\": [0], \"inputHigh\": [1],
  \"outputLow\": [0], \"outputHigh\": [1]}").startsWith "format:"

end Englib.Tests.NetGraphFloat
