/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Water.Wet
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Water.Wet

/-!
# Wet steam certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWetSteam.close`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The claimed enthalpy is within the tolerance of the wet steam enthalpy of IAPWS-IF97.** -/
theorem VerifiedWetSteam.close (V : VerifiedWetSteam) :
    |(V.h : ℝ) - IF97.wetEnthalpy V.T V.x| ≤ V.tol := by
  have hb := V.box.abs_sub_le
  have ok : ((|V.h - IF97.Wet.center V.T V.x V.pc| + IF97.Wet.err V.T V.x V.pc V.w : ℚ) : ℝ) ≤
      V.tol := by
    have h := V.ok
    rw [IF97.Wet.errQ_eq, Rat.abs_eq_abs] at h
    exact_mod_cast h
  push_cast at ok
  generalize IF97.Wet.center V.T V.x V.pc = c at hb ok
  generalize IF97.Wet.err V.T V.x V.pc V.w = e at hb ok
  generalize IF97.wetEnthalpy V.T V.x = y at hb ⊢
  have := abs_sub_le (V.h : ℝ) c y
  rw [abs_sub_comm (c : ℝ) y] at this
  linarith

end Englib.Cert
