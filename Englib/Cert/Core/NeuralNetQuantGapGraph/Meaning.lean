/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetQuantGapGraph
public import Englib.Core.NeuralNet.QuantGapGraph

/-!
# NeuralNetQuantGapGraph: what a verified one means

The theorems about verified `quantized-net-gap` certificates of integer network graphs, apart from
the checker so that the checker runs without Mathlib.

## Main statements

* `Cert.VerifiedQuantGapGraph.near`, `Cert.VerifiedQuantGapGraph.same_class`,
  `Cert.VerifiedQuantGapGraph.same_class_of_margin`, `Cert.VerifiedQuantGapGraph.fits`,
  `Cert.VerifiedQuantGapGraph.samples_eq`.
-/

@[expose] public section

open Englib.NeuralNet Englib.NeuralNet.QuantGapGraph

namespace Englib.Cert

/-- **The gap**: for every real input `x` of the box and the integers `q` that it is quantised to
(`Quantised`), output `k` of the integer network, as the real number `s_out (y_k − z_out)`, is
within `gap[k]` of output `k` of the original network at `x`, over the real numbers. -/
theorem VerifiedQuantGapGraph.near (V : VerifiedQuantGapGraph) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) {q : Array ℤ} (hq : Quantised V.Q x q) {k : ℕ}
    (hk : k < V.gap.length) :
    |at0 (V.Q.real q) k - at0 (gEval V.Q.ref.toList x) k| ≤ (V.gap.getD k 0 : ℚ) :=
  QuantGapGraph.near V.ok (fun c hc => by rw [V.okClaims]; exact List.mem_append_left _ hc)
    hx hq hk

/-- **The same class**: where the original gives output `c` more than output `k` by more than the
sum of their gaps, the integer network gives `c` more than `k`, in integers. A certificate of
`net-graph-proof` for the original can prove that margin on the whole box. -/
theorem VerifiedQuantGapGraph.same_class (V : VerifiedQuantGapGraph) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) {q : Array ℤ} (hq : Quantised V.Q x q) {c k : ℕ}
    (hc : c < V.gap.length) (hk : k < V.gap.length)
    (hm : ((V.gap.getD c 0 + V.gap.getD k 0 : ℚ) : ℝ) <
      at0 (gEval V.Q.ref.toList x) c - at0 (gEval V.Q.ref.toList x) k) :
    at0 (IntGraph.out V.Q.ops q) k < at0 (IntGraph.out V.Q.ops q) c := by
  have hn : V.gap.length = V.Q.n := V.okSizes.1.resolve_left fun h => by simp [h] at hc
  exact lt_of_gap V.ok V.okSizes.2.2 (fun c hc => by
    rw [V.okClaims]; exact List.mem_append_left _ hc) hx hq hc hk (hn ▸ hc) (hn ▸ hk) hm

/-- **The same class, from a claim on the margin**: with `(c, k, d)` among the margins, where the
original gives output `c` more than output `k` by more than `d`, the integer network gives `c` more
than `k`, in integers. The bound `d` is usually well below the sum of the two gaps. -/
theorem VerifiedQuantGapGraph.same_class_of_margin (V : VerifiedQuantGapGraph) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) {q : Array ℤ} (hq : Quantised V.Q x q) {c k : ℕ} {d : ℚ}
    (h : (c, k, d) ∈ V.margins)
    (hm : (d : ℝ) < at0 (gEval V.Q.ref.toList x) c - at0 (gEval V.Q.ref.toList x) k) :
    at0 (IntGraph.out V.Q.ops q) k < at0 (IntGraph.out V.Q.ops q) c := by
  have hz := V.okSizes.2.1 _ h
  refine lt_of_margin V.ok V.okSizes.2.2 hx hq hz.1 hz.2 ?_ hm
  rw [V.okClaims]
  exact List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)

/-- **No accumulator and no 32-bit number of the integer network overflows**, for the quantised
integers of any real input of the box, whatever the order of the sums. -/
theorem VerifiedQuantGapGraph.fits (V : VerifiedQuantGapGraph) {x : Array ℝ}
    (hx : BoxA V.Q.lo V.Q.hi x) {q : Array ℤ} (hq : Quantised V.Q x q) :
    ∀ i < V.Q.ops.size, (V.Q.ops.getD i default).Fits (IntGraph.run V.Q.ops q) :=
  check_fits V.ok hx hq

/-- **The integer network gives the recorded output on every sample.** -/
theorem VerifiedQuantGapGraph.samples_eq (V : VerifiedQuantGapGraph) :
    ∀ s ∈ V.samples, IntGraph.out V.Q.ops s.1 = s.2 := by
  have h := V.okSamples
  simp only [samplesOk, List.all_eq_true, beq_iff_eq] at h
  exact h

end Englib.Cert
