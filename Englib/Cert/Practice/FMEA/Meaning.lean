/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.FMEA
public import Englib.Practice.FMEA

/-!
# FMEA certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFmea.every_part`.
* `Cert.VerifiedFmea.actions`.
* `Cert.VerifiedFmea.after`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every part has at least one failure mode.** -/
theorem VerifiedFmea.every_part (V : VerifiedFmea) (p : Fin V.n) : ∃ k, V.data.part k = p :=
  FMEA.Table.every_part (V.data.check_iff.1 V.ok) p

/-- **Every mode at or above the levels has an action.** -/
theorem VerifiedFmea.actions (V : VerifiedFmea) {k : Fin V.m}
    (h : V.data.NeedsAction (V.data.ratings k)) : V.data.action k = true :=
  FMEA.Table.action_of_needs (V.data.check_iff.1 V.ok) h

/-- **The risk priority number expected after an action is below its level.** -/
theorem VerifiedFmea.after (V : VerifiedFmea) {k : Fin V.m} {r : FMEA.Ratings}
    (h : V.data.after k = some r) : r.rpn < V.data.rpnLevel :=
  FMEA.Table.after_ok (V.data.check_iff.1 V.ok) h

end Englib.Cert
