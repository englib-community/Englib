/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetProof
public import Englib.Core.NeuralNet.Farkas

/-!
# NeuralNetProof: what a verified one means

The theorem about verified `relu-proof` certificates, apart from the checker so that the checker
runs without Mathlib.

## Main statements

* `Cert.VerifiedReluProof.holds`.
-/

@[expose] public section

open Englib.NeuralNet

namespace Englib.Cert

/-- **Every input in the box meets the claim**: for every input `x` with
`inputLow ≤ x ≤ inputHigh`, the output `y` of the network (in exact arithmetic) has
`objective · y ≤ bound`. -/
theorem VerifiedReluProof.holds (V : VerifiedReluProof) {x : List ℚ}
    (hx : InBox V.Q.lo V.Q.hi x) : dot V.Q.c (eval V.Q.net x) ≤ V.Q.d :=
  Farkas.sound V.Q V.ok hx

end Englib.Cert
