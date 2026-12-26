/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetIntGraph
public import Englib.Core.NeuralNet.IntGraph

/-!
# NeuralNetIntGraph: what a verified one means

The theorems about verified `quantized-graph-proof` certificates, apart from the checker so that the
checker runs without Mathlib.

## Main statements

* `Cert.VerifiedIntGraph.holds`, `Cert.VerifiedIntGraph.fits`, `Cert.VerifiedIntGraph.samples_eq`.
-/

@[expose] public section

open Englib.NeuralNet

namespace Englib.Cert

/-- **Every integer input of the box gives an output that meets every claim**: for each claim, at
least one of its inequalities `objective · y ≤ bound` holds (the only one, without `anyOf`), with
`y` the output of the network in integer arithmetic under the laws named (`IntGraph.out`). -/
theorem VerifiedIntGraph.holds (V : VerifiedIntGraph) {x : Array ℤ}
    (hx : IntGraph.BoxI (V.Q.lo, V.Q.hi) x) :
    ∀ cl ∈ V.Q.clauses, ∃ q ∈ cl, IntGraph.Ineq.Holds q (IntGraph.out V.Q.ops x) :=
  IntGraph.sound V.ok hx

/-- **No accumulator and no 32-bit number overflows**, for every integer input of the box, whatever
the order of the sums. -/
theorem VerifiedIntGraph.fits (V : VerifiedIntGraph) {x : Array ℤ}
    (hx : IntGraph.BoxI (V.Q.lo, V.Q.hi) x) :
    ∀ i < V.Q.ops.size, (V.Q.ops.getD i default).Fits (IntGraph.run V.Q.ops x) :=
  IntGraph.check_fits V.ok hx

/-- **The network gives the recorded output on every sample.** -/
theorem VerifiedIntGraph.samples_eq (V : VerifiedIntGraph) :
    ∀ s ∈ V.samples, IntGraph.out V.Q.ops s.1 = s.2 := by
  have h := V.okSamples
  simp only [samplesOk, List.all_eq_true, beq_iff_eq] at h
  exact h

end Englib.Cert
