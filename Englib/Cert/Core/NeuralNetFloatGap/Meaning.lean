/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetFloatGap
public import Englib.Core.NeuralNet.FloatGap

/-!
# The gap between a ReLU network in floating point and in exact arithmetic: what a verified
certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReluFloatGap.near`, `Cert.VerifiedReluFloatGap.abs_sub_le`.
-/

@[expose] public section

open Englib.NeuralNet
open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every input in the box gives, run in floating point, outputs within the claimed gaps of
the exact outputs at the same input**: for every input `x` of the box and every output `y` the
network may give when run at `x` with the certificate's precisions (`EvalF`: products rounded to
nearest in their format or exact, sums in any order and grouping, with or without fused
multiply-add, outputs rounded or not), `|y_k − (eval net x)_k| ≤ G_k` for each `k`, with the
same number of outputs. -/
theorem VerifiedReluFloatGap.near (V : VerifiedReluFloatGap) {x y : List ℚ}
    (hx : InBox V.I.l V.I.u x) (hy : EvalF V.P V.I.net x y) : Near y (eval V.I.net x) V.G :=
  evalF_near_of_cellsT V.P V.I.net V.ok.1 V.ok.2.1 V.ok.2.2 hx hy

/-- The same, output by output: `|y_k − (eval net x)_k| ≤ G_k` for every index `k`. -/
theorem VerifiedReluFloatGap.abs_sub_le (V : VerifiedReluFloatGap) {x y : List ℚ}
    (hx : InBox V.I.l V.I.u x) (hy : EvalF V.P V.I.net x y) (k : ℕ) :
    |y.getD k 0 - (eval V.I.net x).getD k 0| ≤ V.G.getD k 0 :=
  (V.near hx hy).abs_sub_le k

end Englib.Cert
