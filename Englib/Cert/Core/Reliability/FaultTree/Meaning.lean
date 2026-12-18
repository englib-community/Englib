/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Reliability.FaultTree
public import Englib.Core.Reliability.FaultTree
public import Englib.Core.Reliability.SinglePoint

/-!
# FaultTree: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFaultTree.prob_le`.
* `Cert.VerifiedFaultTree.no_single_point`.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory ProbabilityTheory

namespace Englib.Cert

/-- **The probability of the top event is at most `limit`**, for every probability `μ` in which
the basic events `E i` are measurable, have probabilities in their ranges, and are independent
if the certificate says so. -/
theorem VerifiedFaultTree.prob_le (V : VerifiedFaultTree) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    (hI : V.indep = true → iIndepSet E μ)
    (hp : ∀ i, ((V.p i).1 : ℝ) ≤ μ.real (E i) ∧ μ.real (E i) ≤ (V.p i).2) :
    μ.real (FaultTree.event E V.t) ≤ V.limit :=
  (FaultTree.bounds_spec hE hI hp V.t).2.trans (by exact_mod_cast V.ok)

/-- **No single failure causes the top event**, if the certificate claims it: for every basic
event `i` of the tree, the top event does not happen when `i` happens alone. -/
theorem VerifiedFaultTree.no_single_point (V : VerifiedFaultTree) (h : V.single = true)
    {i : ℕ} (hi : i ∈ V.t.leaves) : FaultTree.alone i V.t = false := by
  have e := V.singleOk h
  by_contra hne
  have : i ∈ FaultTree.singlePoints V.t :=
    FaultTree.mem_singlePoints.2 ⟨hi, by simpa using hne⟩
  simp [e] at this

end Englib.Cert
