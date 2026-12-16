/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.WaveSpeed
public import Englib.Maritime.Waves

/-!
# Deep-water wave speed certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWaveSpeed.in_range`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The crests travel at a speed in the range claimed.** -/
theorem VerifiedWaveSpeed.in_range (V : VerifiedWaveSpeed) :
    (V.lo : ℝ) ≤ Waves.frequency V.g V.kw / V.kw ∧ Waves.frequency V.g V.kw / V.kw ≤ V.hi := by
  obtain ⟨hg, hk, hlo, hhi, h1, h2⟩ := V.ok
  have hg' : (0 : ℝ) ≤ V.g := by exact_mod_cast hg
  have hk' : (0 : ℝ) < V.kw := by exact_mod_cast hk
  have e := Waves.speed_sq hg' hk'
  have c0 : 0 ≤ Waves.frequency V.g V.kw / V.kw := div_nonneg (Real.sqrt_nonneg _) hk'.le
  have a1 : ((V.lo ^ 2 : ℚ) : ℝ) ≤ ((V.g / V.kw : ℚ) : ℝ) := by exact_mod_cast h1
  have a2 : ((V.g / V.kw : ℚ) : ℝ) ≤ ((V.hi ^ 2 : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at a1 a2
  have hlo' : (0 : ℝ) ≤ V.lo := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) ≤ V.hi := by exact_mod_cast hhi
  rw [← e] at a1 a2
  exact ⟨by nlinarith, by nlinarith⟩

end Englib.Cert
