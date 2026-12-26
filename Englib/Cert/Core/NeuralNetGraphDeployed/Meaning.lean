/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphDeployed
public import Englib.Core.NeuralNet.GraphDeployed

/-!
# NeuralNetGraphDeployed: what a verified one means

The theorems about verified `net-graph-deployed` certificates, apart from the checker so that the
checker runs without Mathlib.

## Main statements

* `Cert.VerifiedGraphDeployed.holds`, `Cert.VerifiedGraphDeployed.holds_any`.

That the model of each format holds for rounding to nearest, with or without flushing to zero, is
`Cert.rounds_fmtOfName` and its siblings in `Englib.Cert.Core.NeuralNetFloat.Meaning`.
-/

@[expose] public section

open Englib.NeuralNet

namespace Englib.Cert

/-- **Every output `y` that the network may compute, at every input `x` of the box, meets every
claim**: `objective · y ≤ bound`. "May compute" is `GEvalF`: every rounding that the model of the
certificate's precisions allows, the sums in any order, and a library **meeting the accuracy that
the certificate declares**, an assumption. With `anyOf`, see `holds_any`. -/
theorem VerifiedGraphDeployed.holds (V : VerifiedGraphDeployed) (ha : V.Q.any = [])
    {x y : Array ℚ} (hx : BoxQ V.Q.lo V.Q.hi x) (hy : GEvalF V.P V.L V.Q.ops.toList x y) :
    ∀ cd ∈ V.Q.claims, GraphProof.dotR cd.1 (GraphProof.castA y) ≤ cd.2 :=
  GraphProof.soundF_all V.ok ha hx hy

/-- **Every output that the network may compute, at every input of the box, meets at least one of
the claims of `anyOf`**. Which one may depend on the input and on the roundings. -/
theorem VerifiedGraphDeployed.holds_any (V : VerifiedGraphDeployed) (ha : V.Q.any ≠ [])
    {x y : Array ℚ} (hx : BoxQ V.Q.lo V.Q.hi x) (hy : GEvalF V.P V.L V.Q.ops.toList x y) :
    ∃ v ∈ V.Q.any, GraphProof.Holds v (GraphProof.castA x) (GraphProof.castA y) :=
  GraphProof.soundF_any V.ok ha hx hy

end Englib.Cert
