/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphProof
public import Englib.Core.NeuralNet.GraphProof

/-!
# NeuralNetGraphProof: what a verified one means

The theorems about verified `net-graph-proof` certificates, apart from the checker so that the
checker runs without Mathlib.

## Main statements

* `Cert.VerifiedGraphProof.holds`, `Cert.VerifiedGraphProof.holds_any`.
-/

@[expose] public section

open Englib.NeuralNet

namespace Englib.Cert

/-- **Every real input of the box meets every claim**: `objective · y ≤ bound`, with `y` the value
of the network over the real numbers (`GOp.evalR`). With `anyOf`, see `holds_any`. -/
theorem VerifiedGraphProof.holds (V : VerifiedGraphProof) (ha : V.Q.any = []) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) :
    ∀ cd ∈ V.Q.claims, GraphProof.dotR cd.1 (gEval V.Q.ops.toList x) ≤ cd.2 :=
  GraphProof.sound_all V.ok ha hx

/-- **Every real input of the box meets at least one of the claims of `anyOf`**, with the output of
the network over the real numbers. Which one may depend on the input. -/
theorem VerifiedGraphProof.holds_any (V : VerifiedGraphProof) (ha : V.Q.any ≠ []) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) :
    ∃ v ∈ V.Q.any, GraphProof.Holds v x (gEval V.Q.ops.toList x) :=
  GraphProof.sound_any V.ok ha hx

end Englib.Cert
