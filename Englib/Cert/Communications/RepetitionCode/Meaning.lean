/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.RepetitionCode
public import Englib.Communications.Repetition

/-!
# Repetition code certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRepetitionCode.error_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The coded bit fails at most with the probability claimed**, and never more than one copy. -/
theorem VerifiedRepetitionCode.error_le (V : VerifiedRepetitionCode) :
    Repetition.error V.p ≤ V.e ∧ Repetition.error V.p ≤ V.p :=
  ⟨V.ok.2.2, Repetition.error_le V.ok.1 V.ok.2.1⟩

end Englib.Cert
