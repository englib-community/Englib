/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.Discrete.Defs

/-!
# Common Lyapunov certificates of switched systems: definitions

The certificate of `Englib.Core.Dynamics.Lyapunov.Switched` (see there for what it means) over
`Rat`, with modes `Fin m` and states `Fin n`, without Mathlib, so that the checker runs it.
`Englib.Core.Dynamics.Lyapunov.Switched` proves that it is the model's
(`SwitchedLyapunovCertQ.valid_iff`).
-/

@[expose] public section

namespace Englib

open MatQ

/-- A common Lyapunov certificate for the modes `A_m` over `Rat`:
`StateSpace.SwitchedLyapunovCert` (`SwitchedLyapunovCertQ.toCert`). -/
structure SwitchedLyapunovCertQ (m n : Nat) where
  /-- The Lyapunov matrix, shared by every mode; `V(x) = xᵀ P x`. -/
  P : Fin n → Fin n → Rat
  /-- Lower bound: `V(x) ≥ ε ‖x‖²`. -/
  eps : Rat
  /-- Contraction rate for every mode: `V(A_m x) ≤ ρ V(x)`. -/
  rho : Rat
  /-- Factor of `P − ε I`. -/
  L₁ : Fin n → Fin n → Rat
  /-- Diagonal for `P − ε I`. -/
  D₁ : Fin n → Rat
  /-- For each mode, a factor of `ρ P − A_mᵀ P A_m`. -/
  L₂ : Fin m → Fin n → Fin n → Rat
  /-- For each mode, the diagonal for `ρ P − A_mᵀ P A_m`. -/
  D₂ : Fin m → Fin n → Rat

namespace SwitchedLyapunovCertQ

variable {m n : Nat}

/-- Validity of a common Lyapunov certificate for the modes `A`:
`StateSpace.SwitchedLyapunovCert.Valid` (`SwitchedLyapunovCertQ.valid_iff`). -/
def Valid (A : Fin m → Fin n → Fin n → Rat) (c : SwitchedLyapunovCertQ m n) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho < 1 ∧ PSDCert (sub c.P (smul c.eps one)) c.L₁ c.D₁ ∧
    ∀ k : Fin m, PSDCert (LyapunovCertQ.decayMatrix (A k) c.P c.rho) (c.L₂ k) (c.D₂ k)

instance (A : Fin m → Fin n → Fin n → Rat) (c : SwitchedLyapunovCertQ m n) :
    Decidable (c.Valid A) := by
  unfold Valid; infer_instance

end SwitchedLyapunovCertQ

end Englib
