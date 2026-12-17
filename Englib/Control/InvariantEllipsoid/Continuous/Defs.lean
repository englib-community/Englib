/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.InvariantEllipsoid.Defs

/-!
# Invariant ellipsoids in continuous time: definitions

The certificate of `Englib.Control.InvariantEllipsoid.Continuous` (see there for what it means)
over `Rat`, without Mathlib, so that the checker runs it.
`Englib.Control.InvariantEllipsoid.Continuous` proves that it is the model's
(`CTInvariantEllipsoidCertQ.valid_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

/-- A continuous-time invariant-ellipsoid certificate over `Rat`:
`StateSpace.CTInvariantEllipsoidCert` (`CTInvariantEllipsoidCertQ.toCert`). -/
structure CTInvariantEllipsoidCertQ (n m k : Nat) where
  /-- The ellipsoid matrix: the region is `xᵀ P x ≤ 1`. -/
  P : Fin n → Fin n → Rat
  /-- The decay rate `α`. -/
  alpha : Rat
  /-- The weight `κ` of the disturbance. -/
  kappa : Rat
  /-- The bound `μ` on `|w|²` at each time. -/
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

namespace CTInvariantEllipsoidCertQ

variable {n m k : Nat}

/-- The continuous-time invariance matrix `StateSpace.ctInvMatrix`. -/
def ctInvMatrix (G : DLTIQ n m m) (P : Fin n → Fin n → Rat) (alpha kappa : Rat) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  fromBlocks (sub (neg (add (mul (transpose G.A) P) (mul P G.A))) (smul alpha P))
    (neg (mul P G.B)) (neg (mul (transpose G.B) P)) (smul kappa one)

/-- Validity for `G`: `StateSpace.CTInvariantEllipsoidCert.Valid`
(`CTInvariantEllipsoidCertQ.valid_iff`). -/
def Valid (G : DLTIQ n m m) (c : CTInvariantEllipsoidCertQ n m k) : Prop :=
  PSDCert (ctInvMatrix G c.P c.alpha c.kappa) c.L c.D ∧ 0 ≤ c.kappa ∧
    c.kappa * c.mu ≤ c.alpha ∧
    ∀ j : Fin k, 0 < c.b2 j ∧
      PSDCert (InvariantEllipsoidCertQ.limitMatrix c.P (c.H j) (c.b2 j)) (c.Lb j) (c.Db j)

instance (G : DLTIQ n m m) (c : CTInvariantEllipsoidCertQ n m k) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end CTInvariantEllipsoidCertQ

end Englib
