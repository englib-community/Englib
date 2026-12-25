/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetEquiv
public import Englib.Core.NeuralNet.Equiv

/-!
# Equivalence of two ReLU networks over a box: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReluEquivalence.near`, `Cert.VerifiedReluEquivalence.abs_sub_le`,
  `Cert.VerifiedReluEquivalence.near_fused`, `Cert.VerifiedReluEquivalence.eq_of_zero`.
-/

@[expose] public section

open Englib.NeuralNet
open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every input in the box gives outputs of the two networks within the claimed gaps of each
other**: for every input `x` of the box, the output of the second network (`eval`) and that of
the first (`evalP`: dense maps, each followed by its affine map per output if any, ReLU between
layers), both in exact arithmetic, have the same number of entries and differ by at most `G_k`
in each entry `k`. -/
theorem VerifiedReluEquivalence.near (V : VerifiedReluEquivalence) {x : List ℚ}
    (hx : InBox V.l V.u x) : Near (eval V.net2 x) (evalP V.net1 x) V.G :=
  evalP_near_of_cellsE V.net1 V.net2 V.ok.1 V.ok.2.1 V.ok.2.2 hx

/-- The same, output by output: `|(eval net2 x)_k − (evalP net1 x)_k| ≤ G_k` for every index
`k`. -/
theorem VerifiedReluEquivalence.abs_sub_le (V : VerifiedReluEquivalence) {x : List ℚ}
    (hx : InBox V.l V.u x) (k : ℕ) :
    |(eval V.net2 x).getD k 0 - (evalP V.net1 x).getD k 0| ≤ V.G.getD k 0 :=
  (V.near hx).abs_sub_le k

/-- The same against the first network with its affine maps per output fused into its dense
layers, a network of `NeuralNet.eval` (the two forms are equal, `NeuralNet.evalP_eq_eval`). -/
theorem VerifiedReluEquivalence.near_fused (V : VerifiedReluEquivalence) {x : List ℚ}
    (hx : InBox V.l V.u x) :
    Near (eval V.net2 x) (eval (V.net1.map PLayer.fuse) x) V.G := by
  rw [← evalP_eq_eval]
  exact V.near hx

/-- **Claimed gaps of `0` mean equal outputs**: if every claimed gap is `0`, the two networks
give the same output at every input of the box, entry by entry. -/
theorem VerifiedReluEquivalence.eq_of_zero (V : VerifiedReluEquivalence)
    (h0 : ∀ g ∈ V.G, g = 0) {x : List ℚ} (hx : InBox V.l V.u x) (k : ℕ) :
    (eval V.net2 x).getD k 0 = (evalP V.net1 x).getD k 0 := by
  have h := V.abs_sub_le hx k
  have hg : V.G.getD k 0 = 0 := by
    rcases Nat.lt_or_ge k V.G.length with hk | hk
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      exact h0 _ (List.getElem_mem hk)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
      rfl
  rw [hg] at h
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))

end Englib.Cert
