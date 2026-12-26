/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.RiskControl
public import Englib.Core.Statistics.RiskControl

/-!
# Conformal risk control certificates: what a verified one means

The theorems about verified `conformal-risk-control` certificates that need Mathlib, apart from
the checker so that the checker runs without it.

## Main statements

* `Cert.VerifiedRiskControl.risk_control`: the bound of the expected loss.
* `Cert.VerifiedRiskControl.loss_mem`, `Cert.VerifiedRiskControl.loss_antitone`,
  `Cert.VerifiedRiskControl.loss_last`, `Cert.VerifiedRiskControl.rule`: the calibration losses
  of the certificate meet the hypotheses of that theorem.
-/

@[expose] public section

open MeasureTheory

namespace Englib.Cert

theorem lossAt_succ_le_of_fallsB : ∀ {row : List ℚ} (_ : fallsB row = true) {j : ℕ}
    (_ : j + 1 < row.length), lossAt (j + 1) row ≤ lossAt j row
  | [], _, _, hj => absurd hj (by simp)
  | [_], _, _, hj => absurd hj (by simp)
  | a :: b :: l, h, j, hj => by
    simp only [fallsB, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa [lossAt] using h.1
    | succ j => simpa [lossAt] using lossAt_succ_le_of_fallsB h.2 (j := j) (by simpa using hj)

namespace VerifiedRiskControl

variable (V : VerifiedRiskControl)

/-- The loss of calibration item `i` at the value of position `j`. -/
def loss (i : Fin V.losses.length) (j : Fin (V.last + 1)) : ℚ := lossAt j V.losses[i]

/-- The losses of a calibration item never grow with the parameter. -/
theorem loss_antitone (i : Fin V.losses.length) : Antitone (V.loss i) := by
  have h := V.rows _ (List.getElem_mem i.isLt)
  simp only [lossRowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Fin.antitone_iff_succ_le.mpr fun j => ?_
  exact lossAt_succ_le_of_fallsB h.1.1.1.2 (by have := j.isLt; have := h.1.1.1.1; omega)

/-- At the last value every loss is at most the risk. -/
theorem loss_last (i : Fin V.losses.length) : V.loss i (Fin.last _) ≤ V.risk := by
  have h := V.rows _ (List.getElem_mem i.isLt)
  simp only [lossRowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Every loss is between 0 and the bound. -/
theorem loss_mem (i : Fin V.losses.length) (j : Fin (V.last + 1)) :
    0 ≤ V.loss i j ∧ V.loss i j ≤ V.bound := by
  have h := V.rows _ (List.getElem_mem i.isLt)
  simp only [lossRowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨le_trans h.1.2 (V.loss_antitone i (Fin.le_last j)),
    (V.loss_antitone i (Fin.zero_le j)).trans h.1.1.2⟩

/-- **The choice follows the rule**: the losses of the calibration items at the chosen value,
with the bound for the new item, add up to at most `α (n + 1)`, or the value is the last one. -/
theorem rule : ∑ i, V.loss i ⟨V.chosen, Nat.lt_succ_of_le V.chosen_le⟩ + V.bound ≤
      V.risk * (V.losses.length + 1) ∨
    (⟨V.chosen, Nat.lt_succ_of_le V.chosen_le⟩ : Fin (V.last + 1)) = Fin.last _ := by
  refine V.within.imp (fun h => ?_) fun h => Fin.ext h
  have hs : ∑ i, V.loss i ⟨V.chosen, Nat.lt_succ_of_le V.chosen_le⟩ =
      (V.losses.map (lossAt V.chosen)).sum := by
    simp only [loss]
    exact Fin.sum_univ_fun_getElem V.losses (lossAt V.chosen)
  rwa [hs]

/-- **The expected loss of a new item is at most the risk.** `L` gives, for as many calibration
items as the certificate has and, last, a new one, the loss at each value of the parameter. The
items are exchangeable; every loss is between 0 and the bound, never grows with the parameter
and is at most the risk at the last value. `jhat` is the rule that chooses the value from the
calibration losses, as the certificate does from its own (`rule`). Then the loss of the new item
at the chosen value is at most `risk` on average, over the calibration items and the new one
together. For the new item, and for exchangeability, the hypotheses are evidence. -/
theorem risk_control {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → Fin (V.losses.length + 1) → Fin (V.last + 1) → ℚ) (hL : Measurable L)
    (hex : ∀ σ : Equiv.Perm (Fin (V.losses.length + 1)),
      μ.map (fun ω => L ω ∘ σ) = μ.map L)
    (h0 : ∀ ω i j, 0 ≤ L ω i j) (hB : ∀ ω i j, L ω i j ≤ V.bound)
    (hanti : ∀ ω i, Antitone (L ω i)) (hlast : ∀ ω i, L ω i (Fin.last _) ≤ V.risk)
    (jhat : (Fin V.losses.length → Fin (V.last + 1) → ℚ) → Fin (V.last + 1))
    (hj : ∀ c, ∑ i, c i (jhat c) + V.bound ≤ V.risk * (V.losses.length + 1) ∨
      jhat c = Fin.last _) :
    ∫ ω, (L ω (Fin.last _) (jhat fun i => L ω i.castSucc) : ℝ) ∂μ ≤ V.risk :=
  Statistics.exchangeable_risk_control μ L hL hex h0 hB hanti hlast jhat hj

end VerifiedRiskControl

end Englib.Cert
