/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.Validation
public import Englib.Resources.Nuclear.Validation

/-!
# Validated subcriticality certificates: what they mean

The theorems about verified `k-eff-validation` certificates
(`Englib.Cert.Resources.Nuclear.Validation`) that need Mathlib. The checker keeps the
application's numbers over `Rat`; the model's `Application`, whose real `k_eff` is left free, is
`VerifiedValidation.app`, and the checker's worst bias is the model's
(`Nuclear.worstBiasQ_eq`), so the model's theorem holds for it.

## Main statements

* `Cert.VerifiedValidation.ok'`: the model's check holds, for any real `k_eff`.
* `Cert.VerifiedValidation.keffTrue_lt_one`: subcritical, given the evidence that the code errs
  no more than on the benchmarks **in range**.
-/

@[expose] public section

namespace Englib.Cert

open Nuclear

/-- The model's application, for any real `k_eff` `k` and evidence `p` on the margin. -/
def VerifiedValidation.app (V : VerifiedValidation) (p : Prop) (k : ℝ) : Application :=
  ⟨V.appCode, V.parameters, ⟨V.keffCalc, V.uncertainty, V.margin, p, k⟩⟩

/-- **The model's check holds**, range included, for any real `k_eff`. -/
theorem VerifiedValidation.ok' (V : VerifiedValidation) (p : Prop) (k : ℝ) :
    (V.app p k).Check V.code :=
  ⟨V.ok.1, worstBiasQ_eq V.code.benchmarks ▸ V.ok.2.1, V.ok.2.2⟩

/-- Subcritical, given the evidence in range. -/
theorem VerifiedValidation.keffTrue_lt_one (V : VerifiedValidation) (p : Prop) (k : ℝ)
    (hrep : (V.app p k).InRange V.code → (V.app p k).config.keffTrue -
      (V.app p k).config.keffCalc ≤ worstBias V.code.benchmarks) :
    (V.app p k).config.keffTrue < 1 :=
  Application.keffTrue_lt_one (V.ok' p k) hrep

end Englib.Cert
