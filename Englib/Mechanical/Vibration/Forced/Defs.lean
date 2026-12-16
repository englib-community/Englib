/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Forced harmonic vibration: steady-state response and amplitude bounds: definitions

The definitions of `Englib.Mechanical.Vibration.Forced` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace LinearVibration

/-- A harmonic steady-state certificate: load `F`, circular frequency `Ω`,
amplitudes `a`, `b` and componentwise bounds `A`. -/
structure HarmonicCert (σ K : Type) where
  /-- Load amplitude vector. -/
  F : σ → K
  /-- Excitation circular frequency. -/
  Ω : K
  /-- Cosine amplitudes. -/
  a : σ → K
  /-- Sine amplitudes. -/
  b : σ → K
  /-- Claimed bound on each displacement amplitude. -/
  A : σ → K

namespace HarmonicCert

section Real

end Real

end HarmonicCert

end LinearVibration

end Englib
