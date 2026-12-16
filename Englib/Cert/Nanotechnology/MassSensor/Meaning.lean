/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.MassSensor
public import Englib.Nanotechnology.MassSensor
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Resonant mass sensor certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.sensorMass_eq`.
* `Cert.VerifiedMassSensor.mass_mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The real added mass, read from the frequencies in Hz. -/
noncomputable def sensorMass (k f0 f1 : ℚ) : ℝ :=
  MassSensor.added (k : ℝ) ((2 * Real.pi * f1) ^ 2) ((2 * Real.pi * f0) ^ 2)

end Englib.Cert

namespace Englib.Cert

/-- The added mass is the core over `π²`. -/
lemma sensorMass_eq (k f0 f1 : ℚ) :
    sensorMass k f0 f1 = (sensorCore k f0 f1 : ℝ) / Real.pi ^ 2 := by
  have : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold sensorMass sensorCore MassSensor.added
  push_cast
  rcases eq_or_ne (f0 : ℝ) 0 with h0 | h0 <;> rcases eq_or_ne (f1 : ℝ) 0 with h1 | h1 <;>
    simp [h0, h1] <;> field_simp <;> ring

end Englib.Cert

namespace Englib.Cert

/-- **The added mass is between the two values.** -/
theorem VerifiedMassSensor.mass_mem (V : VerifiedMassSensor) :
    (V.lo : ℝ) ≤ sensorMass V.k V.f0 V.f1 ∧ sensorMass V.k V.f0 V.f1 ≤ V.hi := by
  obtain ⟨hk, hf1, hf, hlo, hhi⟩ := V.ok
  have pl : (sensorPiLo : ℝ) < Real.pi := by
    have := Real.pi_gt_d6
    simp only [sensorPiLo]; push_cast; linarith
  have ph : Real.pi < (sensorPiHi : ℝ) := by
    have := Real.pi_lt_d6
    simp only [sensorPiHi]; push_cast; linarith
  have p0 : (0 : ℝ) < sensorPiLo := by simp only [sensorPiLo]; norm_num
  have hc : (0 : ℚ) ≤ sensorCore V.k V.f0 V.f1 := by
    unfold sensorCore
    have : 1 / V.f0 ^ 2 ≤ 1 / V.f1 ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hf1.le hf 2)
    have : (0 : ℚ) ≤ V.k / 4 := by positivity
    nlinarith
  have hc' : (0 : ℝ) ≤ (sensorCore V.k V.f0 V.f1 : ℝ) := by exact_mod_cast hc
  have hlo' : (V.lo : ℝ) * sensorPiHi ^ 2 ≤ sensorCore V.k V.f0 V.f1 := by exact_mod_cast hlo
  have hhi' : (sensorCore V.k V.f0 V.f1 : ℝ) ≤ V.hi * sensorPiLo ^ 2 := by exact_mod_cast hhi
  have hp : (0 : ℝ) < Real.pi ^ 2 := by positivity
  rw [sensorMass_eq]
  constructor
  · rw [le_div_iff₀ hp]
    rcases le_or_gt (V.lo : ℝ) 0 with hl | hl
    · nlinarith
    · nlinarith [pow_le_pow_left₀ Real.pi_pos.le ph.le 2]
  · rw [div_le_iff₀ hp]
    have : (0 : ℝ) ≤ V.hi := by
      have := sq_nonneg (sensorPiLo : ℝ)
      nlinarith [pow_pos p0 2]
    nlinarith [pow_le_pow_left₀ p0.le pl.le 2]

end Englib.Cert
