/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.Plume
public import Englib.Core.Elementary.Exp
public import Englib.Environmental.Plume
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Chimney plume certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.plume_le_hi`.
* `Cert.VerifiedPlume.ground_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The ground concentration is at most `plumeHi`. -/
theorem plume_le_hi {Q u σy σz H : ℚ} (hQ : 0 ≤ Q) (hu : 0 < u) (hy : 0 < σy) (hz : 0 < σz) :
    Plume.ground Q u σy σz H ≤ (plumeHi Q u σy σz H : ℝ) := by
  have hpi : (plumePiLo : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d6
    simp only [plumePiLo]; push_cast; linarith
  have hp0 : (0 : ℝ) < plumePiLo := by simp only [plumePiLo]; norm_num
  have e := ExpBounds.le_expHi (-(H ^ 2 / (2 * σz ^ 2)))
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hy' : (0 : ℝ) < σy := by exact_mod_cast hy
  have hz' : (0 : ℝ) < σz := by exact_mod_cast hz
  have hQ' : (0 : ℝ) ≤ Q := by exact_mod_cast hQ
  unfold Plume.ground plumeHi
  rw [ExpBounds.expHiQ_eq]
  push_cast at e ⊢
  have a : (Q : ℝ) / (Real.pi * u * σy * σz) ≤ Q / (plumePiLo * u * σy * σz) :=
    div_le_div_of_nonneg_left hQ' (by positivity)
      (by gcongr)
  exact mul_le_mul a e (Real.exp_pos _).le (by positivity)

/-- **The concentration is at most the limit**, for any effective height `H' ≥ H`. -/
theorem VerifiedPlume.ground_le (V : VerifiedPlume) {H' : ℝ} (hH : (V.H : ℝ) ≤ H') :
    Plume.ground V.Q V.u V.σy V.σz H' ≤ V.C := by
  obtain ⟨hQ, hu, hy, hz, hH0, h⟩ := V.ok
  have a := Plume.ground_anti (Q := V.Q) (u := V.u) (σy := V.σy) (σz := V.σz)
    (by exact_mod_cast hQ) (by exact_mod_cast hu) (by exact_mod_cast hy) (by exact_mod_cast hz)
    (by exact_mod_cast hH0) hH
  have b := plume_le_hi (H := V.H) hQ hu hy hz
  have c : ((plumeHi V.Q V.u V.σy V.σz V.H : ℚ) : ℝ) ≤ V.C := by exact_mod_cast h
  exact a.trans (b.trans c)

end Englib.Cert
