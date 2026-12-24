/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraph
public import Englib.Core.NeuralNet.Graph

/-!
# What a verified `net-graph-bounds` certificate proves

The meaning of `Englib.Cert.Core.NeuralNetGraph`, apart so that the checker runs without
Mathlib.

## Main statements

* `Cert.VerifiedGraphNet.mem`: **every input in the box gives outputs within the claimed
  bounds**.

## Tags

certificate, neural network, convolution, residual network
-/

@[expose] public section

namespace Englib.Cert

open Englib.NeuralNet

/-- **Every input in the box gives outputs within the claimed bounds**: the network graph, with
its value over the real numbers (`GOp.evalR`), on any rational input `x` of the box `[l, u]`,
gives outputs between the claimed `A` and `B`. Real arithmetic: a network run in floating point
is the subject of `relu-float-bounds`. -/
theorem VerifiedGraphNet.mem (V : VerifiedGraphNet) {x : List ℚ} (hx : InBox V.l V.u x) :
    BoxA V.A.toArray V.B.toArray (gEval V.ops (x.toArray.map (fun q : ℚ => (q : ℝ)))) := by
  obtain ⟨hlen, hk, hc⟩ := V.ok
  refine gEval_mem_of_cells V.ops hlen hk (fun c hcm => ?_) hx
  have := hc c hcm
  simpa [graphCellOk, Bool.and_eq_true, decide_eq_true_eq] using this

end Englib.Cert
