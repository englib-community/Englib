/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Continuous-time Lyapunov certificates: definitions

The certificate of `Englib.Core.Dynamics.Lyapunov.Continuous` (see there for what it means) over
`Rat`, with states `Fin n`, without Mathlib, so that the checker runs it.
`Englib.Core.Dynamics.Lyapunov.Continuous` proves that it is the model's
(`CTLyapunovCertQ.valid_iff`).
-/

@[expose] public section

namespace Englib

open MatQ

/-- A continuous-time Lyapunov certificate for `ẋ = A x` over `Rat`, with states indexed by
`ι`: `StateSpace.CTLyapunovCert` (`CTLyapunovCertQ.toCert`). -/
structure CTLyapunovCertQ (ι : Type) where
  /-- The Lyapunov matrix; `V(x) = xᵀ P x`. -/
  P : ι → ι → Rat
  /-- Lower bound: `V(x) ≥ ε ‖x‖²`. -/
  eps : Rat
  /-- Decay rate: `V̇ ≤ −2α V`. -/
  alpha : Rat
  /-- Factor of `P − ε I`. -/
  L₁ : ι → ι → Rat
  /-- Diagonal for `P − ε I`. -/
  D₁ : ι → Rat
  /-- Factor of `−(Aᵀ P + P A) − 2α P`. -/
  L₂ : ι → ι → Rat
  /-- Diagonal for `−(Aᵀ P + P A) − 2α P`. -/
  D₂ : ι → Rat

namespace CTLyapunovCertQ

variable {ι : Type} [Enum ι] [DecidableEq ι]

/-- `−(Aᵀ P + P A) − 2α P`. -/
def decayMatrix (A P : ι → ι → Rat) (alpha : Rat) : ι → ι → Rat :=
  sub (neg (add (mul (transpose A) P) (mul P A))) (smul (2 * alpha) P)

/-- Validity of a continuous-time Lyapunov certificate for `A`:
`StateSpace.CTLyapunovCert.Valid` (`CTLyapunovCertQ.valid_iff`). -/
def Valid (A : ι → ι → Rat) (c : CTLyapunovCertQ ι) : Prop :=
  0 < c.eps ∧ 0 < c.alpha ∧ PSDCert (sub c.P (smul c.eps one)) c.L₁ c.D₁ ∧
    PSDCert (decayMatrix A c.P c.alpha) c.L₂ c.D₂

instance (A : ι → ι → Rat) (c : CTLyapunovCertQ ι) : Decidable (c.Valid A) := by
  unfold Valid; infer_instance

end CTLyapunovCertQ

end Englib
