/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.HInfinity.Defs

/-!
# Continuous-time bounded-real certificates: definitions

The definitions of `Englib.Control.HInfinity.Continuous` that the checker runs (see there for
what they mean), without its theorems, so that the checker runs them without Mathlib. The
certificate has the fields of the discrete-time one (`BoundedRealCertQ`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

namespace BoundedRealCertQ

variable {n m p : Nat}

/-- The continuous-time bounded-real matrix
`[[−(AᵀP + PA) − CᵀC, −(PB + CᵀD)], [−(BᵀP + DᵀC), γ² I − DᵀD]]`. Over `Rat`, the model's
`StateSpace.ctBrMatrix` (`ctBrMatrix_eq`); written by hand. -/
def ctBrMatrix (G : DLTIQ n m p) (P : Fin n → Fin n → Rat) (g2 : Rat) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  fromBlocks (sub (neg (add (mul (transpose G.A) P) (mul P G.A))) (mul (transpose G.C) G.C))
    (neg (add (mul P G.B) (mul (transpose G.C) G.D)))
    (neg (add (mul (transpose G.B) P) (mul (transpose G.D) G.C)))
    (sub (smul g2 one) (mul (transpose G.D) G.D))

/-- Validity of the certificate for the continuous-time system with the matrices of `G`: the
model's `StateSpace.CTBoundedRealCert.Valid` (`CTValid_iff`); written by hand. -/
def CTValid (G : DLTIQ n m p) (c : BoundedRealCertQ n m) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (ctBrMatrix G c.P c.gamma2) c.L c.D

instance (G : DLTIQ n m p) (c : BoundedRealCertQ n m) : Decidable (c.CTValid G) := by
  unfold CTValid; infer_instance

end BoundedRealCertQ

end Englib
