/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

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

/-- The steady-state equations `(K − Ω² M) a + Ω C b = F` and `(K − Ω² M) b − Ω C a = 0`, and
`a i² + b i² ≤ A i²`, `A i ≥ 0`, for the matrices `M`, `C`, `K` of `n` degrees of freedom as
functions. Over `Rat`, the model's `Valid` (`ValidQ_iff`); written by hand. -/
def ValidQ {n : Nat} (M C K : Fin n → Fin n → Rat) (c : HarmonicCert (Fin n) Rat) : Prop :=
  (∀ i, MatQ.mulVec (MatQ.sub K (MatQ.smul (c.Ω ^ 2) M)) c.a i + c.Ω * MatQ.mulVec C c.b i =
      c.F i) ∧
    (∀ i, MatQ.mulVec (MatQ.sub K (MatQ.smul (c.Ω ^ 2) M)) c.b i - c.Ω * MatQ.mulVec C c.a i =
      0) ∧
    ∀ i, 0 ≤ c.A i ∧ c.a i ^ 2 + c.b i ^ 2 ≤ c.A i ^ 2

instance {n : Nat} (M C K : Fin n → Fin n → Rat) (c : HarmonicCert (Fin n) Rat) :
    Decidable (ValidQ M C K c) := by
  unfold ValidQ; infer_instance

end HarmonicCert

end LinearVibration

end Englib
