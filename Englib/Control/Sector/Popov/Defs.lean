/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Sector.Defs

/-!
# Popov certificates: definitions

The definitions of `Englib.Control.Sector.Popov` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

namespace LureQ

variable {n m : Nat}

/-- `P + Cᵀ diag(ηᵢ kᵢ) C`. Over `Rat`, the model's `Lure.popovBound` (`popovBound_eq`);
written by hand. -/
def popovBound (G : LureQ n m) (P : Fin n → Fin n → Rat) (eta k : Fin m → Rat) :
    Fin n → Fin n → Rat :=
  add P (mul (mul (transpose G.C) (diagonal fun i => eta i * k i)) G.C)

/-- The Popov matrix of `G` for `P`, `α`, `η`, `τ` and the slopes `k`. Over `Rat`, the model's
`Lure.popovMatrix` (`popovMatrix_eq`); written by hand. -/
def popovMatrix (G : LureQ n m) (P : Fin n → Fin n → Rat) (alpha : Rat)
    (eta tau k : Fin m → Rat) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  let Tk : Fin m → Fin m → Rat := diagonal fun i => tau i * k i
  fromBlocks
    (sub (neg (add (mul (transpose G.A) P) (mul P G.A))) (smul (2 * alpha) (G.popovBound P eta k)))
    (sub (sub (neg (mul P G.B)) (mul (mul (transpose G.A) (transpose G.C)) (diagonal eta)))
      (smul (1 / 2) (mul (transpose G.C) Tk)))
    (sub (sub (neg (mul (transpose G.B) P)) (mul (mul (diagonal eta) G.C) G.A))
      (smul (1 / 2) (mul Tk G.C)))
    (sub (sub (diagonal tau) (mul (mul (diagonal eta) G.C) G.B))
      (mul (mul (transpose G.B) (transpose G.C)) (diagonal eta)))

end LureQ

/-- A Popov certificate over `Rat`: the model's `Lure.PopovCert` (`PopovCertQ.toCert`);
written by hand. -/
structure PopovCertQ (n m : Nat) where
  /-- The Lyapunov matrix. -/
  P : Fin n → Fin n → Rat
  /-- Lower bound: `P ≽ ε I`. -/
  eps : Rat
  /-- The decay rate `α`. -/
  alpha : Rat
  /-- The weights `ηᵢ ≥ 0` of the integral terms. -/
  eta : Fin m → Rat
  /-- The multipliers `τᵢ ≥ 0`. -/
  tau : Fin m → Rat
  /-- The slopes: the sectors are `[0, kᵢ]`. -/
  k : Fin m → Rat
  /-- Factor of `P − ε I`. -/
  L₁ : Fin n → Fin n → Rat
  /-- Diagonal for `P − ε I`. -/
  D₁ : Fin n → Rat
  /-- Factor of the Popov matrix. -/
  L₂ : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- Diagonal for the Popov matrix. -/
  D₂ : Fin n ⊕ Fin m → Rat

namespace PopovCertQ

variable {n m : Nat}

/-- Validity of a Popov certificate for `G`: the model's `Lure.PopovCert.Valid`
(`PopovCertQ.valid_iff`); written by hand. -/
def Valid (G : LureQ n m) (c : PopovCertQ n m) : Prop :=
  0 < c.eps ∧ 0 < c.alpha ∧ (∀ i, 0 ≤ c.eta i ∧ 0 ≤ c.tau i ∧ 0 ≤ c.k i) ∧
    PSDCert (sub c.P (smul c.eps one)) c.L₁ c.D₁ ∧
    PSDCert (G.popovMatrix c.P c.alpha c.eta c.tau c.k) c.L₂ c.D₂

instance (G : LureQ n m) (c : PopovCertQ n m) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end PopovCertQ

end Englib
