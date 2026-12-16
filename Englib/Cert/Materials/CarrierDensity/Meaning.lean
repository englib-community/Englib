/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.CarrierDensity
public import Englib.Core.Elementary.Sqrt
public import Englib.Materials.Semiconductor

/-!
# Doped semiconductor carrier certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCarrierDensity.electrons_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every equilibrium with this doping has at least the electrons claimed.** -/
theorem VerifiedCarrierDensity.electrons_ge (V : VerifiedCarrierDensity) {n p : ℝ}
    (h : Semiconductor.IsDoped V.N V.ni n p) : (V.nmin : ℝ) ≤ n := by
  obtain ⟨b, hle⟩ := V.ok
  have l := SqrtBounds.lo_le b
  push_cast at l
  have h2 : ((V.nmin : ℚ) : ℝ) ≤
      (((V.N + SqrtBounds.lo (V.N ^ 2 + 4 * V.ni ^ 2)) / 2 : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  rw [h.eq]
  linarith

end Englib.Cert
