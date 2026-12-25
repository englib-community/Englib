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

/-- **Every input in the input set meets every claim**: for every input `x` with
`inputLow ≤ x ≤ inputHigh` and `a · x ≤ b` for each input constraint, the output `y` of the
network (in exact arithmetic) has `objective · y ≤ bound` for each claim (`objective` and
`bound`, then those of `claims`). -/
theorem VerifiedReluProof.holds (V : VerifiedReluProof) {x : List ℚ}
    (hx : InBox V.Q.lo V.Q.hi x) (hP : Farkas.InPoly V.X.A V.X.b x) :
    ∀ cd ∈ Farkas.claims V.Q V.X, dot cd.1 (eval V.Q.net x) ≤ cd.2 :=
  Farkas.sound_all V.ok hx hP

end Englib.Cert
