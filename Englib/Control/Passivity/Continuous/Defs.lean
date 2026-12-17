/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Passivity.Defs

/-!
# Continuous-time passivity certificates: definitions

The certificate of `Englib.Control.Passivity.Continuous` (see there for what it means) over
`Rat`, without Mathlib, so that the checker runs it. It has the fields of a discrete-time one
(`PassivityCertQ`); `Englib.Control.Passivity.Continuous` proves that it is the model's
(`PassivityCertQ.validCT_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

namespace PassivityCertQ

variable {n m : Nat}

/-- The continuous-time passivity matrix `StateSpace.ctPasMatrix`. -/
def ctPasMatrix (G : DLTIQ n m m) (P : Fin n → Fin n → Rat) (nu rho : Rat) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  fromBlocks (sub (neg (add (mul (transpose G.A) P) (mul P G.A)))
      (smul rho (mul (transpose G.C) G.C)))
    (sub (sub (transpose G.C) (mul P G.B)) (smul rho (mul (transpose G.C) G.D)))
    (sub (sub G.C (mul (transpose G.B) P)) (smul rho (mul (transpose G.D) G.C)))
    (sub (sub (add G.D (transpose G.D)) (smul nu one)) (smul rho (mul (transpose G.D) G.D)))

/-- Validity of a continuous-time passivity certificate for `G`:
`StateSpace.CTPassivityCert.Valid` (`PassivityCertQ.validCT_iff`). -/
def ValidCT (G : DLTIQ n m m) (c : PassivityCertQ n m) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (ctPasMatrix G c.P c.nu c.rho) c.L c.D

instance (G : DLTIQ n m m) (c : PassivityCertQ n m) : Decidable (c.ValidCT G) := by
  unfold ValidCT; infer_instance

end PassivityCertQ

end Englib
