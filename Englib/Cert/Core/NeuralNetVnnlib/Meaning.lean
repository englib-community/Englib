/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetVnnlib
public import Englib.Core.NeuralNet.ReluGraph

/-!
# NeuralNetVnnlib: what a verified one means

The theorem about verified `vnnlib-proof` certificates, apart from the checker so that the checker
runs without Mathlib.

## Main statements

* `Cert.VerifiedVnnlib.unsat`.
-/

@[expose] public section

open Englib.NeuralNet

namespace Englib.Cert

/-- **The query is `unsat`**: no input `x` of the network (a list of `n` fractions), with the output
that the network gives it in exact arithmetic, meets all the assertions of the property.
`Vnnlib.Formula.Holds` says what an assertion means. -/
theorem VerifiedVnnlib.unsat (V : VerifiedVnnlib) {x : List ℚ} (hx : x.length = V.n) :
    ¬ ∀ f ∈ V.asserts, f.Holds x (eval V.net x) :=
  ReluGraph.unsat_sound V.ok hx

end Englib.Cert
