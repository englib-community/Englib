/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.StateSpace.Defs

/-!
# Passivity certificates: definitions

The certificate of `Englib.Control.Passivity` (see there for what it means) over `Rat`, with
`n` states and `m` inputs and outputs, without Mathlib, so that the checker runs it.
`Englib.Control.Passivity` proves that it is the model's (`PassivityCertQ.valid_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

/-- A passivity certificate over `Rat`: `StateSpace.PassivityCert` (`PassivityCertQ.toCert`). -/
structure PassivityCertQ (n m : Nat) where
  /-- The storage matrix; `V(x) = xᵀ P x` is the stored energy. -/
  P : Fin n → Fin n → Rat
  /-- The input excess `ν` (`0` for plain passivity). -/
  nu : Rat
  /-- The output excess `ρ` (`0` for plain passivity). -/
  rho : Rat
  /-- Factor of `P`. -/
  L₀ : Fin n → Fin n → Rat
  /-- Diagonal for `P`. -/
  D₀ : Fin n → Rat
  /-- Factor of the passivity matrix `M`. -/
  L : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- Diagonal for `M`. -/
  D : Fin n ⊕ Fin m → Rat

namespace PassivityCertQ

variable {n m : Nat}

/-- The passivity matrix `StateSpace.pasMatrix`, with `AᵀP` and `BᵀP` stored. -/
@[macro_inline]
def pasMatrix (G : DLTIQ n m m) (P : Fin n → Fin n → Rat) (nu rho : Rat) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  let AtP := memo (mul (transpose G.A) P)
  let BtP := memo (mul (transpose G.B) P)
  fromBlocks (sub (sub P (mul AtP G.A)) (smul rho (mul (transpose G.C) G.C)))
    (sub (sub (transpose G.C) (mul AtP G.B)) (smul rho (mul (transpose G.C) G.D)))
    (sub (sub G.C (mul BtP G.A)) (smul rho (mul (transpose G.D) G.C)))
    (sub (sub (sub (add G.D (transpose G.D)) (mul BtP G.B)) (smul nu one))
      (smul rho (mul (transpose G.D) G.D)))

/-- Validity of a passivity certificate for `G`: `StateSpace.PassivityCert.Valid`
(`PassivityCertQ.valid_iff`). -/
def Valid (G : DLTIQ n m m) (c : PassivityCertQ n m) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (pasMatrix G c.P c.nu c.rho) c.L c.D

instance (G : DLTIQ n m m) (c : PassivityCertQ n m) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end PassivityCertQ

end Englib
