/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.FeatureControl
public import Englib.Manufacturing.FeatureControl

/-!
# Feature-control certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFeatureControl.frame_ok`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every frame obeys the rule set** given in the certificate. -/
theorem VerifiedFeatureControl.frame_ok (V : VerifiedFeatureControl) {f : FCF.Frame}
    (hf : f ∈ V.D.frames) :
    f.sym < V.R.nSym ∧ 0 < f.tol ∧ (∀ d ∈ f.datums, d < V.D.nDatum) ∧ f.datums.Nodup ∧
      f.datums.length ≤ V.R.maxDatums ∧ (V.R.use f.sym).ok f.datums = true :=
  FCF.Drawing.frame_ok V.ok hf

end Englib.Cert
