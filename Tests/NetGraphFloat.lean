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

/-- `binary32` sums, exact products, outputs rounded to `binary16`. -/
def Pmix : Prec := ⟨none, Englib.Float.Fmt.binary32, some Englib.Float.Fmt.binary16⟩

/- A sum of three inputs, each exactly 1: 3 in exact arithmetic. The exact claim [3, 3] holds
for `net-graph-bounds` but is **refused** in floating point, where the rounding must be left
room for; [2.99, 3.01] passes. -/
def sum3 : List GOp := [.affine 0 #[#[(0, 1), (1, 1), (2, 1)]] #[0]]
#guard decide (Cert.GraphNetCheck sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [3] [3])
#guard !decide (Cert.GraphFloatCheck P16 sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [3] [3])
#guard decide (Cert.GraphFloatCheck P16 sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [299 / 100]
  [301 / 100])
#guard decide (Cert.GraphFloatCheck Pmix sum3 [1, 1, 1] [1, 1, 1] [1, 1, 1] [299 / 100]
  [301 / 100])

/- A residual sum `x + x` on [1, 1]: one rounding, so [2, 2] is refused, [1.999, 2.001] is
not. -/
#guard !decide (Cert.GraphFloatCheck P16 [.add 0 0] [1] [1] [1] [2] [2])
#guard decide (Cert.GraphFloatCheck P16 [.add 0 0] [1] [1] [1] [1999 / 1000] [2001 / 1000])

/- ReLU and max pooling are exact: the exact bounds pass in floating point. -/
#guard decide (Cert.GraphFloatCheck P16 [.relu 0, .maxpool 1 #[#[0, 1]]] [-1, 2] [3, 5] [1, 1]
  [2] [5])

/- The leaky ReLU: slopes 0 and 1 are exact, other slopes round their product (and both ends
of the box are widened by the bound `u |a lo| + η` on its error). -/
#guard leakyLoF P16 0 (-2) 3 = leakyLo 0 (-2) 3
#guard leakyHiF P16 1 (-2) 3 = leakyHi 1 (-2) 3
#guard leakyLoF P16 (1 / 10) (-2) 3 < leakyLo (1 / 10) (-2) 3
#guard decide (Cert.GraphFloatCheck P16 [.leaky 0 0] [-2] [3] [1] [0] [3])
#guard !decide (Cert.GraphFloatCheck P16 [.leaky 0 (1 / 10)] [-2] [3] [1] [-1 / 5] [3])
#guard decide (Cert.GraphFloatCheck P16 [.leaky 0 (1 / 10)] [-2] [3] [1] [-201 / 1000]
  [3001 / 1000])
/- With `output`, the product may be rounded in `format` then in `output` (a library computing
in `binary32` and storing in `binary16`): the error bound covers both roundings. -/
#guard leakyLoF Pmix (1 / 10) (-2) 3 < leakyLoF P16 (1 / 10) (-2) 3
#guard decide (Cert.GraphFloatCheck Pmix [.leaky 0 (1 / 10)] [-2] [3] [1] [-201 / 1000]
  [3001 / 1000])
/- With no input below 0, nothing is rounded: the exact bounds pass. -/
#guard decide (Cert.GraphFloatCheck P16 [.leaky 0 (1 / 10)] [1] [3] [1] [1] [3])

/- The sigmoid, tanh and softmax are **refused**: no floating-point model. -/
#guard !decide (Cert.GraphFloatCheck P16 [.sigmoid 0] [0] [1] [1] [0] [1])
#guard !decide (Cert.GraphFloatCheck P16 [.tanh 0] [0] [1] [1] [-1] [1])
#guard !decide (Cert.GraphFloatCheck P16 [.softmax 0] [0, 0] [1, 1] [1, 1] [0, 0] [1, 1])

/- Overflow: 70000 is above the largest `binary16` number 65504, so even a wide claim is
refused; in `binary32` it passes. -/
#guard !decide (Cert.GraphFloatCheck P16 [.affine 0 #[#[(0, 1)]] #[0]] [0] [70000] [1] [-10 ^ 6]
  [10 ^ 6])
#guard decide (Cert.GraphFloatCheck (Prec.uniform Englib.Float.Fmt.binary32)
  [.affine 0 #[#[(0, 1)]] #[0]] [0] [70000] [1] [-10 ^ 6] [10 ^ 6])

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
#guard (verdict "{\"kind\": \"net-graph-float-bounds\", \"format\": \"binary17\",
  \"nodes\": [{\"op\": \"relu\"}], \"inputLow\": [0], \"inputHigh\": [1],
  \"outputLow\": [0], \"outputHigh\": [1]}").startsWith "format:"

end Englib.Tests.NetGraphFloat
