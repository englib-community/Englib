/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.Irrigation
public import Englib.OtherEngineering.Irrigation

/-!
# Irrigation certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedIrrigation.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The water applied is at least the gross need. -/
theorem VerifiedIrrigation.enough (V : VerifiedIrrigation) :
    Irrigation.gross V.Kc V.ET₀ V.Pe V.e ≤ V.W := by
  obtain ⟨he, -, hW, h⟩ := V.ok
  unfold Irrigation.gross Irrigation.net
  rw [div_le_iff₀ he]
  exact max_le (mul_nonneg hW he.le) (by linarith)

end Englib.Cert
