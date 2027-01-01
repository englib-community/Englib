/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.Hoeffding
public import Englib.Core.Statistics.Hoeffding

/-!
# Sample mean bounds: what a verified certificate means

The theorem about verified certificates that needs Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSampleMeanBound.rejects`: a mean beyond the bound makes the recorded average
  improbable.
-/

@[expose] public section

open Englib.Cert Englib.Statistics MeasureTheory ProbabilityTheory

namespace Englib.Cert

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The mean is beyond the bound only with bad luck.** Take any independent quantities within the
limits of the certificate, as many as its samples, with a common mean at or beyond its bound.
The probability that their average is as favourable as that of the samples (as low for an upper
bound, as high for a lower one) is at most the risk. -/
theorem VerifiedSampleMeanBound.rejects (W : VerifiedSampleMeanBound)
    (X : Fin W.data.samples.length → Ω → ℝ) (hind : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (W.data.low : ℝ) W.data.high)
    {mean : ℝ} (hmean : ∀ i, μ[X i] = mean) :
    let avg : Ω → ℝ := fun ω => (∑ i, X i ω) / W.data.samples.length
    let seen : ℝ := W.data.samples.sum / W.data.samples.length
    (W.data.upper = true → (W.data.bound : ℝ) ≤ mean →
      μ.real {ω | avg ω ≤ seen} ≤ W.data.risk) ∧
    (W.data.upper = false → mean ≤ W.data.bound →
      μ.real {ω | seen ≤ avg ω} ≤ W.data.risk) := by
  obtain ⟨⟨low, high, upper, bound, risk, xs⟩, valid⟩ := W
  dsimp only at X hind hm hb hmean ⊢
  constructor
  · rintro rfl hbound
    have h : Hoeffding.shows low high bound risk xs = true := by
      have hid : SampleMeanBoundData.mirror ⟨low, high, true, bound, risk, xs⟩ = id := by
        funext v; simp [SampleMeanBoundData.mirror]
      simpa [SampleMeanBoundData.shows, hid] using valid
    exact Hoeffding.shows_sound h X hind hm hb hmean hbound
  · rintro rfl hbound
    have hneg : SampleMeanBoundData.mirror ⟨low, high, false, bound, risk, xs⟩ = Neg.neg := by
      funext v; simp [SampleMeanBoundData.mirror]
    have h : Hoeffding.shows (-high) (-low) (-bound) risk (xs.map Neg.neg) = true := by
      simpa [SampleMeanBoundData.shows, hneg] using valid
    have hlen : (xs.map Neg.neg).length = xs.length := List.length_map ..
    let e := finCongr hlen
    have key := Hoeffding.shows_sound (μ := μ) (mean := -mean) h (fun i ω => -X (e i) ω)
      ((hind.precomp e.injective).comp (fun _ x => -x) (fun _ => measurable_neg))
      (fun i => (hm (e i)).neg)
      (fun i => (hb (e i)).mono fun ω hω => by
        push_cast; exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩)
      (fun i => by rw [integral_neg, hmean])
      (by push_cast; exact neg_le_neg hbound)
    have hsum : ((xs.map Neg.neg).sum : ℝ) = -(xs.sum : ℝ) := by
      rw [← List.sum_neg]; push_cast; rfl
    have hset : {ω | (xs.sum : ℝ) / xs.length ≤ (∑ i, X i ω) / xs.length}
        = {ω | (∑ i, -X (e i) ω) / (xs.map Neg.neg).length
            ≤ ((xs.map Neg.neg).sum : ℝ) / (xs.map Neg.neg).length} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finset.sum_neg_distrib, e.sum_comp (X · ω),
        hsum, hlen, neg_div, neg_div, neg_le_neg_iff]
    rw [hset]
    exact key

end Englib.Cert
