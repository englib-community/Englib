/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetQuantGap
public import Englib.Core.NeuralNet.QuantGap

/-!
# The gap between a quantised network and its reference: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedQuantGap.near`, `Cert.VerifiedQuantGap.abs_sub_le`, `Cert.VerifiedQuantGap.acc`.
-/

@[expose] public section

open Englib.NeuralNet
open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every input in the box gives, through the quantised network, dequantised outputs within
the claimed gaps of the reference outputs**: for every rational input `x` of the box, the input
quantised with the certificate's rounding (`quantIn`), run through the quantised network in
integer arithmetic (`qEval`) and dequantised with the scale and zero point of the last layer
(`s_out (q_y − z_out)`), is within `G_k` of the reference output `(eval ref x)_k` for each `k`,
with the same number of outputs. -/
theorem VerifiedQuantGap.near (V : VerifiedQuantGap) {x : List ℚ} (hx : InBox V.l V.u x) :
    Near (deq (qgOut V.net V.I.s V.I.z).1 (qgOut V.net V.I.s V.I.z).2
      (qEval V.R (V.net.map (·.Q)) (quantIn V.R V.I x))) (eval (V.net.map (·.ref)) x) V.G :=
  quant_near_of_cells V.R V.I V.net V.ok.1 V.ok.2.1 V.ok.2.2.2.2 hx

/-- The same, output by output: `|s_out (q_y,k − z_out) − (eval ref x)_k| ≤ G_k` for every
index `k`. -/
theorem VerifiedQuantGap.abs_sub_le (V : VerifiedQuantGap) {x : List ℚ}
    (hx : InBox V.l V.u x) (k : ℕ) :
    |(deq (qgOut V.net V.I.s V.I.z).1 (qgOut V.net V.I.s V.I.z).2
      (qEval V.R (V.net.map (·.Q)) (quantIn V.R V.I x))).getD k 0 -
      (eval (V.net.map (·.ref)) x).getD k 0| ≤ V.G.getD k 0 :=
  (V.near hx).abs_sub_le k

/-- **No accumulator overflows**: for every rational input `x` (in the box or not), every
accumulator of every layer of the quantised network run on the quantised input has
`|b| + Σ |w_j (q_j − zx)| ≤ 2^(bits − 1) − 1`, so every partial sum, in any order, fits a
`bits`-bit integer. -/
theorem VerifiedQuantGap.acc (V : VerifiedQuantGap) (x : List ℚ) :
    AccFits V.R (2 ^ (V.bits - 1) - 1) (V.net.map (·.Q)) (quantIn V.R V.I x) :=
  accFits_of V.R _ _ V.ok.2.2.2.1 (quantIn_range V.R V.I V.ok.2.2.1 x)

end Englib.Cert
