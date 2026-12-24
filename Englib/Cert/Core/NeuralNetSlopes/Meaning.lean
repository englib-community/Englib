/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetSlopes
public import Englib.Core.NeuralNet.Slope

/-!
# What a verified `net-graph-slopes` certificate proves

The meaning of `Englib.Cert.Core.NeuralNetSlopes`, apart so that the checker runs without
Mathlib.

## Main statements

* `Cert.VerifiedSlopes.lipschitz`: **the claimed Lipschitz bounds hold over the box**.
* `Cert.VerifiedSlopes.monotone`: **each claimed monotonicity holds over the box**.

## Tags

certificate, neural network, monotonicity, Lipschitz constant
-/

@[expose] public section

namespace Englib.Cert

open Englib.NeuralNet Finset

/-- **The claimed Lipschitz bounds hold over the box**: for any real inputs `x`, `y` of the box
and any output `k` with a claimed row, `|f_k(y) − f_k(x)| ≤ Σ_j L[k][j] |y_j − x_j|`, with the
network's value over the real numbers (`GOp.evalR`). -/
theorem VerifiedSlopes.lipschitz (V : VerifiedSlopes) {x y : Array ℝ} (hx : BoxA V.l V.u x)
    (hy : BoxA V.l V.u y) {k : ℕ} (hk : k < V.L.size) :
    |at0 (gEval V.ops y) k - at0 (gEval V.ops x) k| ≤
      ∑ j ∈ range V.l.size, ((at0 (rowOf V.L k) j : ℚ) : ℝ) * |at0 y j - at0 x j| := by
  obtain ⟨h1, h2, _⟩ := V.ok
  refine abs_sub_le_lipschitz (gEval_slope V.ops hx hy h1 k) _ (fun j hj => ?_)
  simp only [slopeLipOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h2
  exact_mod_cast h2 k hk j hj

/-- **Each claimed monotonicity holds over the box**: for a claim `(k, j, increasing)` and real
inputs `x`, `y` of the box equal except in input `j`, with `x_j ≤ y_j`, output `k` does not
decrease if `increasing` is true and does not increase otherwise. -/
theorem VerifiedSlopes.monotone (V : VerifiedSlopes) {k j : ℕ} {inc : Bool}
    (hc : (k, j, inc) ∈ V.mono) {x y : Array ℝ} (hx : BoxA V.l V.u x) (hy : BoxA V.l V.u y)
    (hxy : ∀ i, i ≠ j → at0 y i = at0 x i) (hj : at0 x j ≤ at0 y j) :
    if inc then at0 (gEval V.ops x) k ≤ at0 (gEval V.ops y) k
    else at0 (gEval V.ops y) k ≤ at0 (gEval V.ops x) k := by
  obtain ⟨h1, _, h3⟩ := V.ok
  simp only [slopeMonoOk, List.all_eq_true] at h3
  have hm := h3 _ hc
  have hs := gEval_slope V.ops hx hy h1 k
  cases inc with
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq] at hm ⊢
    have := le_of_slope_nonneg hs fun i _ => by
      by_cases hij : i = j
      · subst hij; exact Or.inl ⟨hm, by linarith⟩
      · exact Or.inr (Or.inr (by rw [hxy i hij, sub_self]))
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hm ⊢
    obtain ⟨s, hsb, hd⟩ := hs
    have : at0 (gEval V.ops y) k - at0 (gEval V.ops x) k ≤ 0 := by
      rw [hd]
      refine sum_nonpos fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        have : ((at0 (rowOf (outSlopes V.ops V.l V.u).2.2 k) i : ℚ) : ℝ) ≤ 0 := by
          exact_mod_cast hm
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hsb i).2]) (by linarith)
      · simp only [hxy i hij, sub_self, mul_zero, le_refl]
    linarith

end Englib.Cert
