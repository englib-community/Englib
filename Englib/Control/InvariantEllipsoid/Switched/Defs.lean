/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.InvariantEllipsoid.Defs

/-!
# Invariant ellipsoids of switched systems: definitions

The certificate of `Englib.Control.InvariantEllipsoid.Switched` (see there for what it means)
over `Rat`, with `r` modes, without Mathlib, so that the checker runs it.
`Englib.Control.InvariantEllipsoid.Switched` proves that it is the model's
(`SwitchedInvariantEllipsoidCertQ.valid_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

/-- A common invariant ellipsoid for `r` modes over `Rat`:
`StateSpace.SwitchedInvariantEllipsoidCert` (`SwitchedInvariantEllipsoidCertQ.toCert`). -/
structure SwitchedInvariantEllipsoidCertQ (r n m k : Nat) where
  /-- The ellipsoid matrix, shared by every mode. -/
  P : Fin n → Fin n → Rat
  /-- The decay factor `λ` per step. -/
  lam : Rat
  /-- The weight `κ` of the disturbance. -/
  kappa : Rat
  /-- The bound `μ` on `|w|²` at each step. -/
  mu : Rat
  /-- For each mode, the factor of its invariance matrix. -/
  L : Fin r → Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- For each mode, the diagonal for its invariance matrix. -/
  D : Fin r → Fin n ⊕ Fin m → Rat
  /-- The rows `h_j` of the limits. -/
  H : Fin k → Fin n → Rat
  /-- The bounds `b_j²`. -/
  b2 : Fin k → Rat
  /-- Factors of the limit matrices. -/
  Lb : Fin k → Unit ⊕ Fin n → Unit ⊕ Fin n → Rat
  /-- Diagonals for the limit matrices. -/
  Db : Fin k → Unit ⊕ Fin n → Rat

namespace SwitchedInvariantEllipsoidCertQ

variable {r n m k : Nat}

/-- The part of the certificate for mode `j`: an ordinary invariant-ellipsoid certificate. -/
def modeCert (c : SwitchedInvariantEllipsoidCertQ r n m k) (j : Fin r) :
    InvariantEllipsoidCertQ n m k :=
  ⟨c.P, c.lam, c.kappa, c.mu, c.L j, c.D j, c.H, c.b2, c.Lb, c.Db⟩

/-- Validity for the modes `G`: each mode's part is valid
(`StateSpace.SwitchedInvariantEllipsoidCert.Valid`, `SwitchedInvariantEllipsoidCertQ.valid_iff`). -/
def Valid (G : Fin r → DLTIQ n m m) (c : SwitchedInvariantEllipsoidCertQ r n m k) : Prop :=
  ∀ j : Fin r, (c.modeCert j).Valid (G j)

instance (G : Fin r → DLTIQ n m m) (c : SwitchedInvariantEllipsoidCertQ r n m k) :
    Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end SwitchedInvariantEllipsoidCertQ

end Englib
