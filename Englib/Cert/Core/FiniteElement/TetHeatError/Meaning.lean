/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.TetHeatError
public import Englib.Core.FiniteElement.TetTime
public import Englib.Core.FiniteElement.TetCover

/-!
# TetHeatError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTetHeat.err_le`.
* `Cert.VerifiedTetHeat.integral_union`.
* `Cert.VerifiedTetHeatGoal.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory Set

namespace Englib.Cert

/-- **At every time after 0, the error in stored heat is at most `tol²`**: for every solution `u`
of the model over time (`HyperTet.Evo.Sol`) and every time `t > 0` of step `i`,
`Σ ∫ m (u − u_h)² ≤ tol²` over the tetrahedra. -/
theorem VerifiedTetHeat.err_le (V : VerifiedTetHeat) (S : V.E.Sol) {i : ℕ} (hi : i < V.E.N)
    {t : ℝ} (ht : t ∈ Icc (V.E.tm i : ℝ) (V.E.tm (i + 1))) (h0 : 0 < t) :
    S.err i t ≤ (V.tol : ℝ) ^ 2 :=
  (S.err_le V.ok (e := fun i => V.e.getD i 0) V.start V.step i hi t ht h0).trans
    (by exact_mod_cast V.bound i hi)

/-- **The tetrahedra do not overlap**: two of them meet on a set of zero volume, so a sum of
integrals over the tetrahedra is the integral over the solid they make up. -/
theorem VerifiedTetHeat.integral_union (V : VerifiedTetHeat) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ∀ k < V.E.M.n, IntegrableOn f (V.E.M.T k)) :
    ∫ z in V.E.M.region, f z = ∑ k ∈ Finset.range V.E.M.n, ∫ z in V.E.M.T k, f z :=
  V.E.M.integral_union (V.E.M.sepOk_of_coverOk V.cover) hf

/-- **The quantity stays in `[lo, hi]` during the whole period**: for every solution `u` of the
model over time and every time `t > 0` from `times[first]` to `times[last]`,
`lo ≤ Σ wₖ ∫ u ≤ hi`. -/
theorem VerifiedTetHeatGoal.within {V : VerifiedTetHeat} (G : VerifiedTetHeatGoal V) (S : V.E.Sol)
    {t : ℝ} (ht : t ∈ Icc (V.E.tm G.first : ℝ) (V.E.tm G.last)) (h0 : 0 < t) :
    (G.lo : ℝ) ≤ S.quant G.w t ∧ S.quant G.w t ≤ G.hi := by
  obtain ⟨hab, hb, hN⟩ := G.mem
  have key := S.err_le V.ok (e := fun i => V.e.getD i 0) V.start V.step
  by_cases he : t = V.E.tm G.last
  · obtain ⟨i, hi⟩ : ∃ i, G.last = i + 1 := ⟨G.last - 1, by omega⟩
    have hs := G.stop
    rw [hi] at hs he hN
    have hlt : i < V.E.N := by omega
    have hm : (V.E.tm (i + 1) : ℝ) ∈ Icc (V.E.tm i : ℝ) (V.E.tm (i + 1)) :=
      right_mem_Icc.2 (V.ok.tm_lt hlt).le
    rw [he] at h0 ⊢
    exact S.quant_end V.ok hlt hs (key i hlt _ hm h0)
  · have hlt : t < V.E.tm G.last := lt_of_le_of_ne ht.2 he
    -- The step that holds `t`.
    obtain ⟨i, h1, h2, h3, h4⟩ : ∃ i, G.first ≤ i ∧ i < G.last ∧ (V.E.tm i : ℝ) ≤ t ∧
        t ≤ V.E.tm (i + 1) := by
      by_contra hn
      push Not at hn
      have : ∀ j, G.first ≤ j → j ≤ G.last → (V.E.tm j : ℝ) ≤ t := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact fun _ => ht.1
        | succ j hj ih => exact fun h => (hn j hj (by omega) (ih (by omega))).le
      exact absurd (this _ hab le_rfl) (not_le.2 hlt)
    have hN' : i < V.E.N := by omega
    obtain ⟨g0, g1⟩ := G.steps i h1 h2
    exact S.quant_within V.ok hN' g0 g1 ⟨h3, h4⟩ (key i hN' t ⟨h3, h4⟩ h0)

end Englib.Cert
