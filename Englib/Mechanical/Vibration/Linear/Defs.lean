/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Linear vibration: definitions

The definitions of `Englib.Mechanical.Vibration.Linear` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace LinearVibration

/-- A natural-frequency certificate over `Rat` for `n` degrees of freedom: the model's
`FreqCert` (`FreqCertQ.toCert`); written by hand. -/
structure FreqCertQ (n : Nat) where
  /-- Lower bound `λ` for every `ω²`. -/
  lam : Rat
  /-- `ε > 0` with `M ≽ ε I`. -/
  eps : Rat
  /-- Factor of `M − ε I`. -/
  L₀ : Fin n → Fin n → Rat
  /-- Diagonal for `M − ε I`. -/
  D₀ : Fin n → Rat
  /-- Factor of `K − λ M`. -/
  L : Fin n → Fin n → Rat
  /-- Diagonal for `K − λ M`. -/
  D : Fin n → Rat

namespace FreqCertQ

/-- Validity of a frequency certificate for the undamped system with mass matrix `M` and
stiffness matrix `K`. The model's `FreqCert.Valid` (`FreqCertQ.valid_iff`); written by hand. -/
def Valid {n : Nat} (M K : Fin n → Fin n → Rat) (c : FreqCertQ n) : Prop :=
  0 < c.eps ∧ MatQ.PSDCert (MatQ.sub M (MatQ.smul c.eps MatQ.one)) c.L₀ c.D₀ ∧
    MatQ.PSDCert (MatQ.sub K (MatQ.smul c.lam M)) c.L c.D

instance {n : Nat} (M K : Fin n → Fin n → Rat) (c : FreqCertQ n) : Decidable (c.Valid M K) := by
  unfold Valid; infer_instance

end FreqCertQ

end LinearVibration

end Englib
