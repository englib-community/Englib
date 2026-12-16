/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.Stimulus
public import Englib.Biomedical.StrengthDuration

/-!
# Nerve stimulus certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStimulus.current_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The threshold is reached within the limit**, with this pulse width and every longer one. -/
theorem VerifiedStimulus.current_le (V : VerifiedStimulus) {t' : ℚ} (h : V.t ≤ t') :
    StrengthDuration.current V.Irh V.chron t' ≤ V.Imax :=
  (StrengthDuration.current_anti V.ok.1 V.ok.2.1 V.ok.2.2.1 h).trans V.ok.2.2.2

end Englib.Cert
