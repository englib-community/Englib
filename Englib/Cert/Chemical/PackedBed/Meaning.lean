/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.PackedBed
public import Englib.Chemical.PackedBed

/-!
# Packed bed pressure drop certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPackedBed.drop_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The pressure drop is at most the one claimed**, at every superficial speed from 0 to the
one given (Ergun's equation). -/
theorem VerifiedPackedBed.drop_le (V : VerifiedPackedBed) {w : ℚ} (h0 : 0 ≤ w) (hw : w ≤ V.v) :
    V.L * PackedBed.gradient PackedBed.ergunA PackedBed.ergunB V.μ V.ρ V.ε V.d w ≤ V.Δp := by
  obtain ⟨hμ, hρ, hε, hε1, hd, -, hL, h⟩ := V.ok
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hL) h
  exact PackedBed.gradient_mono (by norm_num [PackedBed.ergunA])
    (by norm_num [PackedBed.ergunB]) hμ hρ hε hε1 hd h0 hw

end Englib.Cert
