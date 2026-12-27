/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetProof
public import Englib.Core.NeuralNet.ReluGraph

/-!
# NeuralNetProof: what a verified one means

The theorem about verified `relu-proof` certificates, apart from the checker so that the checker
runs without Mathlib.

## Main statements

* `Cert.VerifiedReluProof.holds`: every claim holds.
* `Cert.VerifiedReluProof.holds_any`: with `anyOf`, at least one of its claims holds.
* `Cert.VerifiedReluProof.unsafe_empty`: the same, as a set of forbidden pairs that is never met.
-/

@[expose] public section

open Englib.NeuralNet

namespace Englib.Cert

/-- **Every input in the input set meets every claim**: for every input `x` with
`inputLow ≤ x ≤ inputHigh` and `a · x ≤ b` for each input constraint, the output `y` of the
network (in exact arithmetic) has `objective · y ≤ bound` for each claim (`objective` and
`bound`, then those of `claims`). With `anyOf` there is no such claim: see `holds_any`. -/
theorem VerifiedReluProof.holds (V : VerifiedReluProof) {x : List ℚ}
    (hx : InBox V.Q.lo V.Q.hi x) (hP : Farkas.InPoly V.X.A V.X.b x) :
    ∀ cd ∈ Farkas.claims V.Q V.X, dot cd.1 (eval V.Q.net x) ≤ cd.2 :=
  ReluGraph.sound_all V.ok hx hP

/-- **Every input in the input set meets at least one of the claims of `anyOf`**: for every input
`x` of the box that meets the input constraints, with the output `y` of the network (in exact
arithmetic), some claim has `inputs · x + objective · y ≤ bound` (`<` when strict). Which one may
depend on `x`. -/
theorem VerifiedReluProof.holds_any (V : VerifiedReluProof) (ha : V.X.any ≠ []) {x : List ℚ}
    (hx : InBox V.Q.lo V.Q.hi x) (hP : Farkas.InPoly V.X.A V.X.b x) :
    ∃ v ∈ V.X.any, v.Holds x (eval V.Q.net x) :=
  ReluGraph.sound_any V.ok ha hx hP

/-- **No input gives a forbidden output**: when every pair of an input and an output in the set
`Bad` breaks every claim of `anyOf` (as the counterexamples of a property break its negated atoms),
no input of the input set gives an output in `Bad`. -/
theorem VerifiedReluProof.unsafe_empty (V : VerifiedReluProof) (ha : V.X.any ≠ [])
    {Bad : List ℚ → List ℚ → Prop} (hb : ∀ x y, Bad x y → ∀ v ∈ V.X.any, ¬ v.Holds x y)
    {x : List ℚ} (hx : InBox V.Q.lo V.Q.hi x) (hP : Farkas.InPoly V.X.A V.X.b x) :
    ¬ Bad x (eval V.Q.net x) := fun h => by
  obtain ⟨v, hv, h'⟩ := V.holds_any ha hx hP
  exact hb _ _ h v hv h'

end Englib.Cert
