/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.StateSpace.Defs

/-!
# Invariant ellipsoids: definitions

The certificate of `Englib.Control.InvariantEllipsoid` (see there for what it means) over `Rat`,
with `n` states, `m` disturbance inputs and `k` limits, without Mathlib, so that the checker runs
it. `Englib.Control.InvariantEllipsoid` proves that it is the model's
(`InvariantEllipsoidCertQ.valid_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

/-- An invariant-ellipsoid certificate over `Rat`: `StateSpace.InvariantEllipsoidCert`
(`InvariantEllipsoidCertQ.toCert`). -/
structure InvariantEllipsoidCertQ (n m k : Nat) where
  /-- The ellipsoid matrix: the region is `xᵀ P x ≤ 1`. -/
  P : Fin n → Fin n → Rat
  /-- The decay factor `λ` per step. -/
  lam : Rat
  /-- The weight `κ` of the disturbance. -/
  kappa : Rat
  /-- The bound `μ` on `|w|²` at each step. -/
  mu : Rat
  /-- Factor of the invariance matrix. -/
  L : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- Diagonal for the invariance matrix. -/
  D : Fin n ⊕ Fin m → Rat
  /-- The rows `h_j` of the limits. -/
  H : Fin k → Fin n → Rat
  /-- The bounds `b_j²`. -/
  b2 : Fin k → Rat
  /-- Factors of the limit matrices. -/
  Lb : Fin k → Unit ⊕ Fin n → Unit ⊕ Fin n → Rat
  /-- Diagonals for the limit matrices. -/
  Db : Fin k → Unit ⊕ Fin n → Rat

namespace InvariantEllipsoidCertQ

variable {n m k : Nat}

/-- The invariance matrix `StateSpace.invMatrix`, with `AᵀP` and `BᵀP` stored. -/
@[macro_inline]
def invMatrix (G : DLTIQ n m m) (P : Fin n → Fin n → Rat) (lam kappa : Rat) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  let AtP := memo (mul (transpose G.A) P)
  let BtP := memo (mul (transpose G.B) P)
  fromBlocks (sub (smul lam P) (mul AtP G.A)) (neg (mul AtP G.B)) (neg (mul BtP G.A))
    (sub (smul kappa one) (mul BtP G.B))

/-- The limit matrix `StateSpace.limitMatrix`: `[[b², hᵀ], [h, P]]`. -/
def limitMatrix (P : Fin n → Fin n → Rat) (h : Fin n → Rat) (b2 : Rat) :
    Unit ⊕ Fin n → Unit ⊕ Fin n → Rat :=
  fromBlocks (fun _ _ => b2) (fun _ j => h j) (fun i _ => h i) P

/-- Validity of an invariant-ellipsoid certificate for `G`:
`StateSpace.InvariantEllipsoidCert.Valid` (`InvariantEllipsoidCertQ.valid_iff`). -/
def Valid (G : DLTIQ n m m) (c : InvariantEllipsoidCertQ n m k) : Prop :=
  PSDCert (invMatrix G c.P c.lam c.kappa) c.L c.D ∧ 0 ≤ c.lam ∧ 0 ≤ c.kappa ∧
    c.lam + c.kappa * c.mu ≤ 1 ∧
    ∀ j : Fin k, 0 < c.b2 j ∧ PSDCert (limitMatrix c.P (c.H j) (c.b2 j)) (c.Lb j) (c.Db j)

instance (G : DLTIQ n m m) (c : InvariantEllipsoidCertQ n m k) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end InvariantEllipsoidCertQ

end Englib
