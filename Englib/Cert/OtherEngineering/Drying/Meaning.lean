/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.Drying
public import Englib.OtherEngineering.Drying

/-!
# Drying certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDrying.removed_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The water removed is at most the claim**, and the dry matter is kept. -/
theorem VerifiedDrying.removed_le (V : VerifiedDrying) :
    Drying.removed V.m V.w1 V.w2 ≤ V.Wmax ∧
      Drying.dried V.m V.w1 V.w2 * (1 - V.w2) = V.m * (1 - V.w1) :=
  ⟨V.ok.2.2, Drying.dry_matter (by linarith [V.ok.1, V.ok.2.1])⟩

end Englib.Cert
