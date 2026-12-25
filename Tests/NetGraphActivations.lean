/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.NeuralNet.Graph
import Englib.Cert.Core.NeuralNetGraph
import Englib.Cert.Core.NeuralNetSlopes

/-!
# Tests: leaky ReLU of any slope and max pooling over groups in network graphs

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests.NetGraphActivations

open NeuralNet

/- The bounds of the leaky ReLU over an interval. Slope 1/10 on [−2, 3]: [−1/5, 3] (monotone).
Slope 2 (above 1, still increasing) on [−1, 1]: [−2, 1]. Slope −1 (`|x|`) on [−2, 3]: [0, 3];
on [−3, −1]: [1, 3]; on [1, 2]: [1, 2]. Slope −1/2 on [−4, 1]: [0, 2]. -/
#guard (leakyLo (1 / 10) (-2) 3, leakyHi (1 / 10) (-2) 3) = (-1 / 5, 3)
#guard (leakyLo 2 (-1) 1, leakyHi 2 (-1) 1) = (-2, 1)
#guard (leakyLo (-1) (-2) 3, leakyHi (-1) (-2) 3) = (0, 3)
#guard (leakyLo (-1) (-3) (-1), leakyHi (-1) (-3) (-1)) = (1, 3)
#guard (leakyLo (-1) 1 2, leakyHi (-1) 1 2) = (1, 2)
#guard (leakyLo (-1 / 2) (-4) 1, leakyHi (-1 / 2) (-4) 1) = (0, 2)

/- Whole graphs. `|x|` on [−1, 2] lies in [0, 2]: the claim [0, 2] passes, [1/10, 2] and
[0, 19/10] do not. A slope of 3 on [−1, 1] gives [−3, 1]. -/
#guard decide (Cert.GraphNetCheck [.leaky 0 (-1)] [-1] [2] [1] [0] [2])
#guard !decide (Cert.GraphNetCheck [.leaky 0 (-1)] [-1] [2] [1] [1 / 10] [2])
#guard !decide (Cert.GraphNetCheck [.leaky 0 (-1)] [-1] [2] [1] [0] [19 / 10])
#guard decide (Cert.GraphNetCheck [.leaky 0 3] [-1] [1] [1] [-3] [1])
#guard !decide (Cert.GraphNetCheck [.leaky 0 3] [-1] [1] [1] [-2] [1])

/- Max pooling over groups: on x ∈ [0, 1] × [2, 3] × [−1, 4], max(x₀, x₁) ∈ [2, 3],
max(x₀, x₂) ∈ [0, 4], max(x₂) = x₂; a group of the three gives [2, 4]. -/
def pool3 : List GOp := [.maxpool 0 #[#[0, 1], #[0, 2], #[2], #[0, 1, 2]]]
#guard decide (Cert.GraphNetCheck pool3 [0, 2, -1] [1, 3, 4] [1, 1, 1] [2, 0, -1, 2] [3, 4, 4, 4])
#guard !decide (Cert.GraphNetCheck pool3 [0, 2, -1] [1, 3, 4] [1, 1, 1] [2, 1, -1, 2]
  [3, 4, 4, 4])
/- An empty group is refused. -/
#guard !decide (Cert.GraphNetCheck [.maxpool 0 #[#[]]] [0] [1] [1] [0] [0])
/- Global max pooling of 6 entries in 2 channels: {0, 1, 2} and {3, 4, 5}. -/
#guard Cert.globalGroups 6 2 = #[#[0, 1, 2], #[3, 4, 5]]

/- Slopes. `|x|` (slope −1) on [−1, 1] has slopes in [−1, 1]: Lipschitz 1 holds, 1/2 does not,
and it is neither increasing nor decreasing; on [−2, −1] it decreases with slope exactly −1.
A slope of 3 on [−1, 1] gives slopes in [1, 3]: increasing, Lipschitz 3. The maximum of x₀ and
2 x₁ has slopes in [0, 1] and [0, 2]. -/
#guard decide (Cert.SlopesCheck [.leaky 0 (-1)] #[-1] #[1] #[#[1]] [])
#guard !decide (Cert.SlopesCheck [.leaky 0 (-1)] #[-1] #[1] #[#[1 / 2]] [])
#guard !decide (Cert.SlopesCheck [.leaky 0 (-1)] #[-1] #[1] #[] [(0, 0, true)])
#guard !decide (Cert.SlopesCheck [.leaky 0 (-1)] #[-1] #[1] #[] [(0, 0, false)])
#guard (outSlopes [.leaky 0 (-1)] #[-2] #[-1]).2 = (#[#[-1]], #[#[-1]])
#guard decide (Cert.SlopesCheck [.leaky 0 3] #[-1] #[1] #[#[3]] [(0, 0, true)])
def maxTwo : List GOp := [.affine 0 #[#[(0, 1)], #[(1, 2)]] #[0, 0], .maxpool 1 #[#[0, 1]]]
#guard (outSlopes maxTwo #[0, 0] #[1, 1]).2 = (#[#[0, 0]], #[#[1, 2]])
#guard decide (Cert.SlopesCheck maxTwo #[0, 0] #[1, 1] #[#[1, 2]] [(0, 0, true), (0, 1, true)])

/- JSON: the new operations are read, and old certificates read as before. -/
def jsonAbs : String := "{\"kind\": \"net-graph-bounds\",
  \"nodes\": [{\"op\": \"leakyRelu\", \"slope\": \"-1\"},
              {\"op\": \"maxpool\", \"groups\": [[0, 1], [1]]},
              {\"op\": \"globalMaxPool\", \"channels\": 1}],
  \"inputLow\": [-1, -3], \"inputHigh\": [2, -2],
  \"outputLow\": [2], \"outputHigh\": [3]}"
#guard (Cert.verifyGraphNetJson jsonAbs).isOk
#guard !(Cert.verifyGraphNetJson (jsonAbs.replace "\"outputHigh\": [3]" "\"outputHigh\": [2]")).isOk
#guard !(Cert.verifyGraphNetJson (jsonAbs.replace "[[0, 1], [1]]" "[[0, 2], [1]]")).isOk
#guard !(Cert.verifyGraphNetJson (jsonAbs.replace "[[0, 1], [1]]" "[[0, 1], []]")).isOk
#guard !(Cert.verifyGraphNetJson (jsonAbs.replace "\"channels\": 1" "\"channels\": 3")).isOk

/- The bounds of the leaky ReLU hold for every slope. -/
example (a lo hi : ℚ) (x : ℝ) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    (leakyLo a lo hi : ℝ) ≤ leakyRR a x ∧ leakyRR a x ≤ (leakyHi a lo hi : ℝ) :=
  leaky_mem h1 h2

end Englib.Tests.NetGraphActivations
