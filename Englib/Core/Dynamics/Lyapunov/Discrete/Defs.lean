/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Discrete-time Lyapunov certificates: definitions

The certificate of `Englib.Core.Dynamics.Lyapunov.Discrete` (see there for what it means) over
`Rat`, with states `Fin n`, without Mathlib, so that the checker runs it.
`Englib.Core.Dynamics.Lyapunov.Discrete` proves that it is the model's
(`LyapunovCertQ.valid_iff`).
-/

@[expose] public section

namespace Englib

open MatQ

/-- A Lyapunov certificate for `x ↦ A x` over `Rat`: `StateSpace.LyapunovCert`
(`LyapunovCertQ.toCert`). -/
structure LyapunovCertQ (n : Nat) where
  /-- The Lyapunov matrix; `V(x) = xᵀ P x`. -/
  P : Fin n → Fin n → Rat
  /-- Lower bound: `V(x) ≥ ε ‖x‖²`. -/
  eps : Rat
  /-- Contraction rate: `V(A x) ≤ ρ V(x)`. -/
  rho : Rat
  /-- Factor of `P − ε I`. -/
  L₁ : Fin n → Fin n → Rat
  /-- Diagonal for `P − ε I`. -/
  D₁ : Fin n → Rat
  /-- Factor of `ρ P − Aᵀ P A`. -/
  L₂ : Fin n → Fin n → Rat
  /-- Diagonal for `ρ P − Aᵀ P A`. -/
  D₂ : Fin n → Rat

namespace LyapunovCertQ

variable {n : Nat}

/-- `ρ P − Aᵀ P A`, with `Aᵀ P` stored (`MatQ.memo`). -/
@[macro_inline]
def decayMatrix {ι : Type} [Enum ι] (A P : ι → ι → Rat) (rho : Rat) : ι → ι → Rat :=
  sub (smul rho P) (mul (memo (mul (transpose A) P)) A)

/-- Validity of a Lyapunov certificate for `A`: `StateSpace.LyapunovCert.Valid`
(`LyapunovCertQ.valid_iff`). -/
def Valid (A : Fin n → Fin n → Rat) (c : LyapunovCertQ n) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho < 1 ∧ PSDCert (sub c.P (smul c.eps one)) c.L₁ c.D₁ ∧
    PSDCert (decayMatrix A c.P c.rho) c.L₂ c.D₂

instance (A : Fin n → Fin n → Rat) (c : LyapunovCertQ n) : Decidable (c.Valid A) := by
  unfold Valid; infer_instance

end LyapunovCertQ

end Englib
