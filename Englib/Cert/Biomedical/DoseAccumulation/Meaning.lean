/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.DoseAccumulation
public import Englib.Biomedical.Pharmacokinetics

/-!
# Repeated dosing certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDoseAccumulation.peak_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every peak, after any number of doses, is at most the claim.** -/
theorem VerifiedDoseAccumulation.peak_le (V : VerifiedDoseAccumulation) (n : ℕ) :
    Dosing.peak V.d V.r n ≤ V.cmax := by
  obtain ⟨hd, hr, hr1, h⟩ := V.ok
  exact (Dosing.peak_le hd hr hr1 n).trans h

end Englib.Cert
