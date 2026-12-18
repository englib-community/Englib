/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.MercatorScale
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Elementary.Trig
public import Englib.Geomatic.Mercator

/-!
# Mercator scale factor certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMercatorScale.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The scale factor is between 1 and the value claimed.** -/
theorem VerifiedMercatorScale.within (V : VerifiedMercatorScale) :
    1 ≤ Mercator.scale V.phi ∧ Mercator.scale V.phi ≤ V.S := by
  obtain ⟨hphi, hc, hS⟩ := V.ok
  rw [Rat.abs_eq_abs] at hphi
  rw [TrigBounds.cosLoQ_eq] at hc hS
  have m := TrigBounds.mem_half hphi
  have l := TrigBounds.cosLo_le V.phi
  have hc' : (0 : ℝ) < (TrigBounds.cosLo V.phi : ℝ) := by exact_mod_cast hc
  have hS' : (1 : ℝ) ≤ (V.S : ℝ) * (TrigBounds.cosLo V.phi : ℝ) := by exact_mod_cast hS
  refine ⟨Mercator.one_le_scale m.1 m.2, ?_⟩
  have hcos : 0 < Real.cos V.phi := lt_of_lt_of_le hc' l
  have hSp : (0 : ℝ) ≤ V.S := by nlinarith
  unfold Mercator.scale
  rw [div_le_iff₀ hcos]
  nlinarith [mul_le_mul_of_nonneg_left l hSp]

end Englib.Cert
