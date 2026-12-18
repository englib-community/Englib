/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.Cantilever
public import Englib.Nanotechnology.Cantilever
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cantilever frequency certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCantilever.freq_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The beam vibrates at least at the frequency claimed**: `(2 π f)²` is at most the square
of its angular frequency. -/
theorem VerifiedCantilever.freq_ge (V : VerifiedCantilever) :
    (2 * Real.pi * V.fmin) ^ 2 ≤ (Cantilever.freqSqQ V.E V.ρ V.a V.w V.t V.L : Rat) := by
  obtain ⟨-, -, -, -, -, -, hf, h⟩ := V.ok
  have hpi : Real.pi ≤ (cantileverPiHi : ℝ) := by
    have := Real.pi_lt_d6
    simp only [cantileverPiHi]; push_cast; linarith
  have hf' : (0 : ℝ) ≤ V.fmin := by exact_mod_cast hf
  have h' : (((2 * cantileverPiHi * V.fmin) ^ 2 : Rat) : ℝ) ≤
      (Cantilever.freqSqQ V.E V.ρ V.a V.w V.t V.L : Rat) := by exact_mod_cast h
  refine le_trans ?_ h'
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by gcongr) 2

end Englib.Cert
