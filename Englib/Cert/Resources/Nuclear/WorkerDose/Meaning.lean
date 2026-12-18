/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.WorkerDose
public import Englib.Resources.Nuclear.DoseLimits

/-!
# Worker dose certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWorkerDose.compliesGiven`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.Nuclear

namespace Englib.Cert

/-- Every worker whose doses the totals bound complies, except for the
evidence the regulation needs. -/
theorem VerifiedWorkerDose.compliesGiven (V : VerifiedWorkerDose) {Area : Type} (w : Worker Area)
    (hg : w.group = V.group) (hu : w.unborn = V.unborn) (hT : V.totals.Bounds w) :
    (V.regulation.rule Area V.reading).CompliesGiven V.regulation.evidence w :=
  Totals.compliesGiven (hg ▸ hu ▸ (Totals.CheckQ_eq _ _ _ _ _ ▸ V.ok)) hT

end Englib.Cert
