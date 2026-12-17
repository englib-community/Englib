/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.CashFlow
public import Englib.Finance.DiscountedCashFlow

/-!
# Cash-flow certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCashFlow.irr_exists`.
* `Cert.VerifiedCashFlow.conventional_real`.
* `Cert.VerifiedCashFlow.irr_unique`.
* `Cert.VerifiedCashFlow.npv_pos_of_le_lo`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- The cash flows over `ℝ`. -/
def VerifiedCashFlow.real (V : VerifiedCashFlow) : Fin V.n → ℝ := fun t => (V.cf t : ℝ)

end Englib.Cert

namespace Englib.Cert


/-- **An IRR lies in the certified bracket.** -/
theorem VerifiedCashFlow.irr_exists (V : VerifiedCashFlow) {lo hi : ℚ}
    (h : V.bracket = some (lo, hi)) :
    ∃ r ∈ Set.Ioo (lo : ℝ) hi, npv r V.real = 0 := by
  have h_V_bracket_spec := V.bracket_spec
  simp only [Englib.npvQ_eq] at h_V_bracket_spec
  obtain ⟨h1, h2, h3, h4⟩ := h_V_bracket_spec lo hi h
  refine exists_irr V.real (by exact_mod_cast h1) (by exact_mod_cast h2) ?_ ?_
  · change 0 < npv (lo : ℝ) (fun t => (V.cf t : ℝ))
    rw [npv_cast]; exact_mod_cast h3
  · change npv (hi : ℝ) (fun t => (V.cf t : ℝ)) < 0
    rw [npv_cast]; exact_mod_cast h4

end Englib.Cert

namespace Englib.Cert


theorem VerifiedCashFlow.conventional_real (V : VerifiedCashFlow) (h : V.conventional = true) :
    Conventional V.real := by
  have h_V_conventional_spec := V.conventional_spec
  simp only [Englib.ConventionalQ_eq] at h_V_conventional_spec
  obtain ⟨⟨h0, hc0⟩, hnn, t, ht, hpos⟩ := h_V_conventional_spec h
  refine ⟨⟨h0, ?_⟩, fun s hs => ?_, t, ht, ?_⟩
  · change ((V.cf ⟨0, h0⟩ : ℚ) : ℝ) < 0
    exact_mod_cast hc0
  · change (0 : ℝ) ≤ ((V.cf s : ℚ) : ℝ)
    exact_mod_cast hnn s hs
  · change (0 : ℝ) < ((V.cf t : ℚ) : ℝ)
    exact_mod_cast hpos

end Englib.Cert

namespace Englib.Cert


/-- **The IRR is unique** for conventional cash flows. -/
theorem VerifiedCashFlow.irr_unique (V : VerifiedCashFlow) (h : V.conventional = true)
    {r₁ r₂ : ℝ} (h₁ : -1 < r₁) (h₂ : -1 < r₂) (e₁ : npv r₁ V.real = 0)
    (e₂ : npv r₂ V.real = 0) : r₁ = r₂ :=
  (V.conventional_real h).irr_unique h₁ h₂ e₁ e₂

end Englib.Cert

namespace Englib.Cert


/-- **Decision rule**: for conventional cash flows with a certified bracket
`[lo, hi]`, every discount rate in `(−1, lo]` gives a positive NPV. -/
theorem VerifiedCashFlow.npv_pos_of_le_lo (V : VerifiedCashFlow) (hc : V.conventional = true)
    {lo hi : ℚ} (h : V.bracket = some (lo, hi)) {r : ℝ} (hr : -1 < r) (hrl : r ≤ lo) :
    0 < npv r V.real := by
  have h_V_bracket_spec := V.bracket_spec
  simp only [Englib.npvQ_eq] at h_V_bracket_spec
  obtain ⟨irr, ⟨hlo, -⟩, e⟩ := V.irr_exists h
  have h1 : (-1 : ℝ) < lo := by exact_mod_cast (h_V_bracket_spec lo hi h).1
  exact ((V.conventional_real hc).npv_pos_iff hr (by linarith) e).2 (lt_of_le_of_lt hrl hlo)

end Englib.Cert
