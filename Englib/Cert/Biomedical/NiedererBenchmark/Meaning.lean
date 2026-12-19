/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.NiedererBenchmark
public import Englib.Biomedical.NiedererBenchmark
public import Englib.Core.Verification.GridConvergence

/-!
# N-version cardiac benchmark certificates: meaning

What a verified `niederer-benchmark` certificate proves (`Englib.Cert.Biomedical.NiedererBenchmark`
runs the check without Mathlib).

## Main statements

* `Cert.VerifiedNiederer.setup_near`: **every set-up value is within the relative tolerance of
  the benchmark's**, the monodomain conductivities included (`527/3950` and `114/6475` S m⁻¹,
  `NiedererBenchmark.sigmaLong_eq`, `NiedererBenchmark.sigmaTrans_eq`).
* `Cert.VerifiedNiederer.fine_runs`: the two runs compared are among the certificate's.
* `Cert.VerifiedNiederer.gci_le`: **the grid convergence index of the activation time at `P8`
  (`0.2` and `0.1` mm, ratio `2`, factor of safety `3`) is at most the claimed uncertainty**.
-/

@[expose] public section

namespace Englib.Cert

open Englib.NiedererBenchmark Englib.Verification.GridConvergence

/-- **Every set-up value is within the relative tolerance of the benchmark's**, in the order of
`NiedererBenchmark.setup`. -/
theorem VerifiedNiederer.setup_near (V : VerifiedNiederer) :
    V.vals.length = setup.length ∧
      ∀ p ∈ V.vals.zip (setup.map (·.2)), Near V.tol p.1 p.2 := by
  have h := V.ok.2.1
  simp only [setupAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- The two runs compared, at `0.1` and `0.2` mm and the same time step, are among the
certificate's. -/
theorem VerifiedNiederer.fine_runs (V : VerifiedNiederer) :
    (fineSpacings.2, V.dtF, V.f₁) ∈ V.runs ∧ (fineSpacings.1, V.dtF, V.f₂) ∈ V.runs :=
  ⟨V.ok.2.2.2.1, V.ok.2.2.2.2.1⟩

/-- **The grid convergence index of the activation time at `P8` is at most the claimed
uncertainty**: refinement ratio `2`, factor of safety `3`, the formal order. -/
theorem VerifiedNiederer.gci_le (V : VerifiedNiederer) :
    gci (fsOther : ℝ) 2 V.pf V.f₁ V.f₂ ≤ V.U := by
  have h := V.ok.2.2.2.2.2
  rw [TwoCheckQ_eq, refinement_ratio] at h
  exact_mod_cast h.gci_le

end Englib.Cert
