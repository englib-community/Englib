/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Sector nonlinearities: definitions

The definitions of `Englib.Control.Sector` (see there for what they mean) over `Rat`, with
states `Fin n` and channels `Fin m`, without Mathlib, so that the checker runs them.
`Englib.Control.Sector` proves that they are the model's (`SectorCertQ.valid_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

/-- A Lur'e system `x[k+1] = A x[k] + B φ[k]`, `y = C x` over `Rat`, with `n` states and `m`
nonlinear channels: `Lure` over `ℚ` (`LureQ.toLure`). -/
structure LureQ (n m : Nat) where
  /-- State matrix. -/
  A : Fin n → Fin n → Rat
  /-- Input matrix of the nonlinearity's output `φ`. -/
  B : Fin n → Fin m → Rat
  /-- Output matrix: the nonlinearity's input is `y = C x`. -/
  C : Fin m → Fin n → Rat

namespace LureQ

variable {n m : Nat}

/-- The sector matrix `Lure.sectorMatrix`, with the products `AᵀP`, `BᵀP` and `Cᵀ T_ab`
stored (`MatQ.memo`), since each of their entries is read many times. -/
@[macro_inline]
def sectorMatrix (G : LureQ n m) (P : Fin n → Fin n → Rat) (rho : Rat) (tau a b : Fin m → Rat) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  let AtP := memo (mul (transpose G.A) P)
  let BtP := memo (mul (transpose G.B) P)
  let CtTab := memo (mul (transpose G.C) (diagonal fun i => tau i * a i * b i))
  let Ts : Fin m → Fin m → Rat := diagonal fun i => tau i * (a i + b i)
  fromBlocks (add (sub (smul rho P) (mul AtP G.A)) (mul CtTab G.C))
    (sub (neg (mul AtP G.B)) (smul (1 / 2) (mul (transpose G.C) Ts)))
    (sub (neg (mul BtP G.A)) (smul (1 / 2) (mul Ts G.C)))
    (sub (diagonal tau) (mul BtP G.B))

end LureQ

/-- A sector certificate over `Rat`: `Lure.SectorCert` (`SectorCertQ.toCert`). -/
structure SectorCertQ (n m : Nat) where
  /-- The Lyapunov matrix. -/
  P : Fin n → Fin n → Rat
  /-- Lower bound: `P ≽ ε I`. -/
  eps : Rat
  /-- The decay factor of `V` per step. -/
  rho : Rat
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

namespace SectorCertQ

variable {n m : Nat}

/-- Validity of a sector certificate for `G`: `Lure.SectorCert.Valid` (`SectorCertQ.valid_iff`). -/
def Valid (G : LureQ n m) (c : SectorCertQ n m) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho < 1 ∧ Nonneg c.tau ∧
    PSDCert (sub c.P (smul c.eps one)) c.L₁ c.D₁ ∧
    PSDCert (G.sectorMatrix c.P c.rho c.tau c.a c.b) c.L₂ c.D₂

instance (G : LureQ n m) (c : SectorCertQ n m) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end SectorCertQ

end Englib
