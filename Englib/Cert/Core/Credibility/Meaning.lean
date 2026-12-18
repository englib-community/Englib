/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Credibility
public import Englib.Core.Credibility

/-!
# Simulation maturity certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPcmm.meets`.
* `Cert.VerifiedNasaCredibility.meets`.
* `Cert.VerifiedRiskCredibility.risk_eq`, `rationale_of_goal_lt`, `rationale_of_assessed_lt`,
  `goal_le_assessed`.
-/

@[expose] public section

open Englib.Credibility
open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every element meets its requirement.** -/
theorem VerifiedPcmm.meets (V : VerifiedPcmm) : ∀ p ∈ V.a.zip V.r, p.2 ≤ p.1 :=
  fun p hp => (colour_green_iff p.1 p.2).1 (V.ok.2.2.2.2 p hp)

end Englib.Cert

namespace Englib.Cert


/-- **Every factor reaches its threshold.** -/
theorem VerifiedNasaCredibility.meets (V : VerifiedNasaCredibility) :
    ∀ p ∈ V.a.zip V.t, p.2 ≤ p.1 :=
  fun p hp => (nasaGap_eq_zero_iff p.1 p.2).1 (V.ok.2.2.2.2 p hp)

end Englib.Cert

namespace Englib.Cert

/-- **The model risk is that of Figure 2 of the FDA 2023 guidance**, influence plus consequence,
unless the certificate declares its own grid. -/
theorem VerifiedRiskCredibility.risk_eq (V : VerifiedRiskCredibility) (h : V.custom = false) :
    V.risk = fda2023Risk V.influence V.consequence := by
  rw [← V.hRisk, V.hGrid h]
  have key : ∀ i j : Fin 3, (fda2023Grid.getD i []).getD j 0 = fda2023Risk i j := by decide
  exact key _ _

/-- **A goal below the level commensurate with model risk comes with a rationale.** -/
theorem VerifiedRiskCredibility.rationale_of_goal_lt (V : VerifiedRiskCredibility)
    {f : String × Factor} (h : f ∈ V.factors) {g : ℕ} (hg : f.2.goal = some g)
    (hlt : g < f.2.commensurate) : f.2.rationale = true :=
  (V.ok f h).rationale_of_goal_lt hg hlt

/-- **An assessed level below the level commensurate with model risk comes with a
justification.** -/
theorem VerifiedRiskCredibility.rationale_of_assessed_lt (V : VerifiedRiskCredibility)
    {f : String × Factor} (h : f ∈ V.factors) {a : ℕ} (ha : f.2.assessed = some a)
    (hlt : a < f.2.commensurate) : f.2.rationale = true :=
  (V.ok f h).rationale_of_assessed_lt ha hlt

/-- **Every assessed level reaches its goal.** -/
theorem VerifiedRiskCredibility.goal_le_assessed (V : VerifiedRiskCredibility)
    {f : String × Factor} (h : f ∈ V.factors) {g a : ℕ} (hg : f.2.goal = some g)
    (ha : f.2.assessed = some a) : g ≤ a :=
  (V.ok f h).goal_le_assessed hg ha

end Englib.Cert
