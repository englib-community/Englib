/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetOnnxVnnlib
public import Englib.Core.NeuralNet.GraphVnnlib

/-!
# NeuralNetOnnxVnnlib: what a verified one means

The theorem about verified `onnx-vnnlib-proof` certificates, apart from the checker so that the
checker runs without Mathlib.

## Main statements

* `Cert.VerifiedOnnxVnnlib.unsat`.
-/

@[expose] public section

open Englib.NeuralNet Englib.NeuralNet.GraphVnnlib

namespace Englib.Cert

/-- **The query is `unsat`**: for every vector `x` of real inputs, some assertion of the property is
false of `x` and of the values that the networks give it (`Onnx.namedR`: the tensors that the
property names, when each network runs on its part of `x` with the operators of ONNX over the real
numbers, `Onnx.Op.evalR`). The problem `V.F.P` is what the reader makes of the bytes of the files
(`V.read`). -/
theorem VerifiedOnnxVnnlib.unsat (V : VerifiedOnnxVnnlib) {x : Array ℝ}
    (hx : x.size = V.F.P.n) :
    ¬ ∀ f ∈ V.F.P.asserts,
      HoldsR (at0 x) (fun k => (Onnx.namedR V.F.P.parts x).getD k 0) f :=
  unsat_sound V.ok hx

end Englib.Cert
