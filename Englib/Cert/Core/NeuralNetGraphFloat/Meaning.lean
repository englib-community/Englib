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
  within the claimed bounds**, if the library meets the accuracy the certificate declares.
* `Cert.okF_smooth_undeclared`: without a declared accuracy, the sigmoid, tanh and softmax are
  refused.

That the model of each format holds for rounding to nearest, with or without flushing to zero,
is `Cert.rounds_fmtOfName` and its siblings in `Englib.Cert.Core.NeuralNetFloat.Meaning`.

## Tags

certificate, neural network, convolution, residual network, floating point
-/

@[expose] public section

namespace Englib.Cert

open Englib.NeuralNet

/-- **Every input in the box gives, in floating point, outputs within the claimed bounds**: for
every output `y` the network graph may give when run with the certificate's precisions and
library (`GEvalF`: affine rows with their products rounded or exact and their sums in any order
and grouping, sums of two vectors and leaky ReLU products rounded, ReLU and max pooling exact,
the sigmoid, tanh and softmax as run with a library **meeting the accuracy the certificate
declares**, `V.L`, an assumption that is part of `GEvalF`), on any input `x` of the box
`[l, u]`. -/
theorem VerifiedGraphFloat.mem (V : VerifiedGraphFloat) {x : List ℚ} {y : Array ℚ}
    (hx : InBox V.l V.u x) (hy : GEvalF V.P V.L V.ops x.toArray y) :
    InBox V.A V.B y.toList := by
  obtain ⟨hlen, hk, hc⟩ := V.ok
  refine gEvalF_mem_of_cells V.P V.L V.ops hlen hk (fun c hcm => ?_) hx hy
  have := hc c hcm
  simpa [graphFloatCellOk, Bool.and_eq_true, decide_eq_true_eq] using this

/-- Without a declared accuracy of the library, the certificate claims nothing about a graph
with a sigmoid, tanh or softmax: no run of the graph exists in the model (`GOp.RunF` is `False`
for them), and the checks refuse them (`GOp.okF` is `false`). -/
theorem okF_smooth_undeclared (P : Prec) (bs : Array (Array ℚ × Array ℚ)) (s : ℕ) :
    (GOp.sigmoid s).okF P Lib.undeclared bs = false ∧
      (GOp.tanh s).okF P Lib.undeclared bs = false ∧
      (GOp.softmax s).okF P Lib.undeclared bs = false := by
  simp [GOp.okF, Lib.undeclared]

end Englib.Cert
