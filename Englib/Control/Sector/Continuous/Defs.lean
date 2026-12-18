/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Sector.Defs

/-!
# Continuous-time sector certificates: definitions

The definitions of `Englib.Control.Sector.Continuous` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

namespace LureQ

variable {n m : Nat}

/-- The continuous-time sector matrix of `G` for `P`, `α`, the multipliers `τ` and the
sectors `[a, b]`. Over `Rat`, the model's `Lure.ctSectorMatrix` (`ctSectorMatrix_eq`); written
by hand. -/
def ctSectorMatrix (G : LureQ n m) (P : Fin n → Fin n → Rat) (alpha : Rat)
    (tau a b : Fin m → Rat) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  let Ts : Fin m → Fin m → Rat := diagonal fun i => tau i * (a i + b i)
  fromBlocks
    (add (sub (neg (add (mul (transpose G.A) P) (mul P G.A))) (smul (2 * alpha) P))
      (mul (mul (transpose G.C) (diagonal fun i => tau i * a i * b i)) G.C))
    (sub (neg (mul P G.B)) (smul (1 / 2) (mul (transpose G.C) Ts)))
    (sub (neg (mul (transpose G.B) P)) (smul (1 / 2) (mul Ts G.C)))
    (diagonal tau)

end LureQ

/-- A continuous-time sector certificate over `Rat`: the model's `Lure.CTSectorCert`
(`CTSectorCertQ.toCert`); written by hand. -/
structure CTSectorCertQ (n m : Nat) where
  /-- The Lyapunov matrix. -/
  P : Fin n → Fin n → Rat
  /-- Lower bound: `P ≽ ε I`. -/
  eps : Rat
  /-- The decay rate `α`. -/
  alpha : Rat
  /-- The multipliers `τᵢ ≥ 0`, one per channel. -/
  tau : Fin m → Rat
  /-- Lower slopes `aᵢ` of the sectors. -/
  a : Fin m → Rat
  /-- Upper slopes `bᵢ` of the sectors. -/
  b : Fin m → Rat
  /-- Factor of `P − ε I`. -/
  L₁ : Fin n → Fin n → Rat
  /-- Diagonal for `P − ε I`. -/
  D₁ : Fin n → Rat
  /-- Factor of the sector matrix. -/
  L₂ : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- Diagonal for the sector matrix. -/
  D₂ : Fin n ⊕ Fin m → Rat

namespace CTSectorCertQ

variable {n m : Nat}

/-- Validity of a continuous sector certificate for `G`: the model's `Lure.CTSectorCert.Valid`
(`CTSectorCertQ.valid_iff`); written by hand. -/
def Valid (G : LureQ n m) (c : CTSectorCertQ n m) : Prop :=
  0 < c.eps ∧ 0 < c.alpha ∧ Nonneg c.tau ∧ PSDCert (sub c.P (smul c.eps one)) c.L₁ c.D₁ ∧
    PSDCert (G.ctSectorMatrix c.P c.alpha c.tau c.a c.b) c.L₂ c.D₂

instance (G : LureQ n m) (c : CTSectorCertQ n m) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end CTSectorCertQ

end Englib
