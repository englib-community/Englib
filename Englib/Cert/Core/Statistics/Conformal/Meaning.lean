/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.Conformal
public import Englib.Core.Statistics.Binomial
public import Englib.Core.Statistics.Conformal

/-!
# Error rate and conformal coverage certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedErrorRateBound.rejects`, `Cert.VerifiedErrorRateBound.counts`.
* `Cert.VerifiedConformalCoverage.covers`, `Cert.VerifiedConformalCoverage.coverage`.
* `Cert.ConformalCoverageData.covered_eq`: the reported count of covered test items.
-/

@[expose] public section

open ProbabilityTheory MeasureTheory
open scoped unitInterval

namespace Englib.Cert.VerifiedErrorRateBound

variable (V : VerifiedErrorRateBound)

/-- **The test set rejects every error rate from `pᵤ` on**: for every error rate `p ≥ pᵤ`, at
most `k` errors in `n` independent items (Mathlib's binomial distribution `Bin(n, p)`) has
probability at most `α`. So `pᵤ` is an upper confidence bound of the error rate at level
`1 − α`, at least the one-sided Clopper–Pearson bound. This is a statement about the
probability of the observed count, not that the error rate is below `pᵤ`. -/
theorem rejects (p : I) (hp : (V.data.bound : ℝ) ≤ p) :
    Bin(V.data.items, p).real (Set.Iic V.data.errors) ≤ (V.data.risk : ℝ) :=
  Statistics.binomial_Iic_le_of_le V.bound_mem.1
    (by exact_mod_cast (Statistics.binomCdf_eq _ _ _).trans_le (Statistics.cdf_le_of_tailOk V.tail))
    p hp

/-- **The counts are those of the listed outcomes**: as many items as outcomes, each `0` or
`1`, and as many errors as outcomes equal to `1`. -/
theorem counts (o : List ℕ) (ho : V.data.outcomes = some o) :
    V.data.items = o.length ∧ V.data.errors = o.count 1 := by
  obtain ⟨h1, hn, hk⟩ := V.counted o ho
  refine ⟨hn, hk.trans ?_⟩
  rw [Statistics.errorCount, List.count]
  refine List.countP_congr fun x hx => ?_
  have := h1 x hx
  rcases x with _ | _ | x <;> simp at this ⊢

end Englib.Cert.VerifiedErrorRateBound

namespace Englib.Cert.ConformalCoverageData

/-- **The covered test items are those whose true label is in their prediction set**: the
count the checker reports is the number of test items with a label that belongs to the set
computed for the item (`Statistics.predictionSet`). A count on the given items, not a bound. -/
theorem covered_eq (d : ConformalCoverageData) :
    d.covered = d.tests.countP fun t =>
      t.2.any fun y => decide (y ∈ Statistics.predictionSet t.1 d.threshold) := by
  unfold covered
  refine List.countP_congr fun t _ => ?_
  rcases t with ⟨s, _ | y⟩
  · simp
  · simp only [Option.any_some, Statistics.mem_predictionSet, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hq⟩
      exact ⟨h, by simpa [List.getD_eq_getElem?_getD, h] using hq⟩
    · rintro ⟨h, hq⟩
      exact ⟨h, by simpa [List.getD_eq_getElem?_getD, h] using hq⟩

end Englib.Cert.ConformalCoverageData

namespace Englib.Cert.VerifiedConformalCoverage

variable (V : VerifiedConformalCoverage)

/-- **A score of rank below `k` among the calibration scores is at most the threshold**: if
fewer than `k` calibration scores are strictly below `x`, then `x ≤ q`. So an answer the
split conformal rule keeps (its score at most the calibration score of rank `k`) is in the
certificate's prediction set. -/
theorem covers (x : ℚ) (hx : Statistics.countLt V.data.scores x < V.data.rank) :
    x ≤ V.data.threshold :=
  Statistics.le_of_countLt_lt V.data.scores V.enough hx

/-- **The coverage guarantee**: `S` gives the scores of `n` calibration items and, last, of a
new item, exchangeable (permuting the `n + 1` positions does not change their distribution);
`qhat` is a rule that leaves at least `k = ⌈(n + 1) (1 − α)⌉` calibration scores at or below
the threshold it computes, as the certificate's threshold does for the certificate's scores
(`enough`). Then the new score is at most the threshold with probability at least `1 − α`.
The probability is over the calibration items and the new item together; that the data are
exchangeable is a hypothesis here and evidence for a certificate. -/
theorem coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → Fin (V.data.scores.length + 1) → ℚ) (hS : Measurable S)
    (hex : ∀ τ : Equiv.Perm (Fin (V.data.scores.length + 1)),
      μ.map (fun ω => S ω ∘ τ) = μ.map S)
    (qhat : (Fin V.data.scores.length → ℚ) → ℚ)
    (hq : ∀ c : Fin V.data.scores.length → ℚ,
      V.data.rank ≤ Statistics.countLe (List.ofFn c) (qhat c)) :
    1 - (V.data.risk : ℝ) ≤ μ.real {ω | S ω (Fin.last _) ≤ qhat fun j => S ω j.castSucc} := by
  refine Statistics.exchangeable_coverage μ S hS hex qhat
    (fun c => by rw [← Statistics.countLe_ofFn]; exact hq c)
    (V.rank_le.trans (Nat.le_succ _)) ?_
  have h : (((V.data.scores.length : ℚ) + 1) * (1 - V.data.risk) : ℝ) ≤ (V.data.rank : ℝ) := by
    exact_mod_cast V.rank_ge
  push_cast at h
  linarith

end Englib.Cert.VerifiedConformalCoverage
