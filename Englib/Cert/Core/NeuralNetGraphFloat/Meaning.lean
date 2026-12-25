/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphFloat
public import Englib.Core.NeuralNet.GraphFloat

/-!
# What a verified `net-graph-float-bounds` certificate proves

The meaning of `Englib.Cert.Core.NeuralNetGraphFloat`, apart so that the checker runs without
Mathlib.

## Main statements

* `Cert.VerifiedGraphFloat.mem`: **every input in the box gives, in floating point, outputs
  within the claimed bounds**.

That the model of each format holds for rounding to nearest, with or without flushing to zero,
is `Cert.rounds_fmtOfName` and its siblings in `Englib.Cert.Core.NeuralNetFloat.Meaning`.

## Tags

certificate, neural network, convolution, residual network, floating point
-/

@[expose] public section

namespace Englib.Cert

open Englib.NeuralNet

/-- **Every input in the box gives, in floating point, outputs within the claimed bounds**: for
every output `y` the network graph may give when run with the certificate's precisions
(`GEvalF`: affine rows with their products rounded or exact and their sums in any order and
grouping, sums of two vectors and leaky ReLU products rounded, ReLU and max pooling exact), on
any input `x` of the box `[l, u]`. -/
theorem VerifiedGraphFloat.mem (V : VerifiedGraphFloat) {x : List ℚ} {y : Array ℚ}
    (hx : InBox V.l V.u x) (hy : GEvalF V.P V.ops x.toArray y) : InBox V.A V.B y.toList := by
  obtain ⟨hlen, hk, hc⟩ := V.ok
  refine gEvalF_mem_of_cells V.P V.ops hlen hk (fun c hcm => ?_) hx hy
  have := hc c hcm
  simpa [graphFloatCellOk, Bool.and_eq_true, decide_eq_true_eq] using this

end Englib.Cert
