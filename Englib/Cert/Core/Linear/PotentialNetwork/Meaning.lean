/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Linear.PotentialNetwork
public import Englib.Core.Linear.VerifiedSolve

/-!
# Potential network certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.abs_pot_sub_le`.
* `Cert.abs_flow_le`.
* `Cert.VerifiedPotentialNetwork.exact`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- If every free potential is within `ε` of `y`, so is every potential. -/
theorem abs_pot_sub_le {n : ℕ} {x y : Fin n → ℚ} {fixed : ℕ → ℚ} {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ i, |x i - y i| ≤ ε) (k : ℕ) : |pot x fixed k - pot y fixed k| ≤ ε := by
  unfold pot
  split_ifs
  · exact h _
  · simpa using hε

/-- The flow of a branch is within `|g| (|flow of v| / |g| + 2 ε)`: the bound used by the
checker. -/
theorem abs_flow_le {n : ℕ} {x y : Fin n → ℚ} {fixed : ℕ → ℚ} {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ i, |x i - y i| ≤ ε) (a b : ℕ) (g : ℚ) :
    |g * (pot x fixed a - pot x fixed b)| ≤
      |g| * (|pot y fixed a - pot y fixed b| + 2 * ε) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg g)
  have ha := abs_pot_sub_le (fixed := fixed) hε h a
  have hb := abs_pot_sub_le (fixed := fixed) hε h b
  calc |pot x fixed a - pot x fixed b|
      = |(pot x fixed a - pot y fixed a) - (pot x fixed b - pot y fixed b) +
          (pot y fixed a - pot y fixed b)| := by ring_nf
    _ ≤ |pot x fixed a - pot y fixed a| + |pot x fixed b - pot y fixed b| +
          |pot y fixed a - pot y fixed b| := by
        refine (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _) |>.trans_eq ?_
        ring
    _ ≤ |pot y fixed a - pot y fixed b| + 2 * ε := by linarith

/-- The check, in Mathlib's words. -/
theorem VerifiedPotentialNetwork.ok' (V : VerifiedPotentialNetwork) :
    VerifiedSolve.RowSumLe (1 - MatQ.asMat V.R * MatQ.asMat V.K) V.q ∧ V.q < 1 ∧
      (∀ i, |(MatQ.asMat V.R *ᵥ (V.f - MatQ.asMat V.K *ᵥ V.v)) i| ≤ V.ρ) ∧ 0 ≤ V.ρ ∧
      (∀ i, V.v i + V.ρ / (1 - V.q) ≤ V.lim i) ∧
      ∀ k, |(V.br k).2.2.1| * (|pot V.v V.fixed (V.br k).1 - pot V.v V.fixed (V.br k).2.1| +
        2 * (V.ρ / (1 - V.q))) ≤ (V.br k).2.2.2 := by
  have h := V.ok
  simp only [VerifiedSolve.rowSumLeQ_iff, VerifiedSolve.residualQ_eq, MatQ.sub_eq,
    MatQ.one_eq, MatQ.mul_eq, Rat.abs_eq_abs] at h
  exact h

/-- **The exact potentials exist; every free potential is within the error bound of `v` and below
its limit, and every branch flow is within its limit.** -/
theorem VerifiedPotentialNetwork.exact (V : VerifiedPotentialNetwork) :
    ∃ u, MatQ.asMat V.K *ᵥ u = V.f ∧ (∀ i, |u i - V.v i| ≤ V.ρ / (1 - V.q) ∧ u i ≤ V.lim i) ∧
      ∀ k, |(V.br k).2.2.1 * (pot u V.fixed (V.br k).1 - pot u V.fixed (V.br k).2.1)| ≤
        (V.br k).2.2.2 := by
  obtain ⟨hG, hq, hρ, h0, hlim, hbr⟩ := V.ok'
  obtain ⟨u, hu, hb⟩ := VerifiedSolve.exists_solution hG hq hρ
  have hε : 0 ≤ V.ρ / (1 - V.q) := div_nonneg h0 (by linarith)
  refine ⟨u, hu, fun i => ⟨hb i, ?_⟩, fun k => (abs_flow_le hε hb _ _ _).trans (hbr k)⟩
  have := (abs_le.mp (hb i)).2
  linarith [hlim i]

end Englib.Cert
