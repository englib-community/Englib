/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.TreatmentTrain
public import Englib.Chemical.WaterTreatment

/-!
# Treatment train certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTreatmentTrain.removal_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The check, in the model's words. -/
theorem VerifiedTreatmentTrain.ok' (V : VerifiedTreatmentTrain) :
    (∀ i, 0 ≤ V.eta i ∧ V.eta i ≤ 1) ∧ V.R ≤ Treatment.removal V.eta := by
  simpa only [TreatmentTrainCheck, Treatment.removalQ_eq] using V.ok

/-- **The train removes at least the share claimed**; the claim is at most the sum of the stage
removals (stages in series never remove more than the sum). -/
theorem VerifiedTreatmentTrain.removal_ge (V : VerifiedTreatmentTrain) :
    V.R ≤ Treatment.removal V.eta ∧ V.R ≤ ∑ i, V.eta i :=
  ⟨V.ok'.2, V.ok'.2.trans
    (Treatment.removal_le_sum (fun i => (V.ok'.1 i).1) (fun i => (V.ok'.1 i).2))⟩

end Englib.Cert
