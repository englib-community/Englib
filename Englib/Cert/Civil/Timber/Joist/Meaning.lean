/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Timber.Joist
public import Englib.Civil.Timber.Joist

/-!
# Joist certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedJoists.within`.
* `Cert.VerifiedJoists.span_ok`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Each joist bends less than its limit**, also under any smaller load. -/
theorem VerifiedJoists.within (V : VerifiedJoists) (i : Fin V.k) {w : ℚ}
    (h : w ≤ V.w i) : Joist.deflection w (V.L i) (V.E i) (V.I i) ≤ V.L i / V.n i := by
  obtain ⟨-, hL, hE, hI, -, hd⟩ := V.ok i
  refine le_trans ?_ hd
  unfold Joist.deflection
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := pow_nonneg hL.le 4
  nlinarith

end Englib.Cert

namespace Englib.Cert

/-- The cube of each span is at most the largest one allowed. -/
theorem VerifiedJoists.span_ok (V : VerifiedJoists) (i : Fin V.k) :
    V.L i ^ 3 ≤ Joist.maxSpanCube (V.w i) (V.E i) (V.I i) (V.n i) := by
  obtain ⟨hw, hL, hE, hI, hn, hd⟩ := V.ok i
  exact (Joist.deflection_le_iff hw hL hE hI hn).1 hd

end Englib.Cert
