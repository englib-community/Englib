/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.StateSpace.Defs

/-!
# Bounded-real certificates (H∞ gain): definitions

The certificate of `Englib.Control.HInfinity` (see there for what it means) over `Rat`, with
`n` states, `m` inputs and `p` outputs, without Mathlib, so that the checker runs it.
`Englib.Control.HInfinity` proves that it is the model's (`BoundedRealCertQ.valid_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

/-- A bounded-real certificate over `Rat`: `StateSpace.BoundedRealCert`
(`BoundedRealCertQ.toCert`). -/
structure BoundedRealCertQ (n m : Nat) where
  /-- The storage matrix; `V(x) = xᵀ P x`. -/
  P : Fin n → Fin n → Rat
  /-- The square of the claimed gain, `γ²`. -/
  gamma2 : Rat
  /-- Factor of `P`. -/
  L₀ : Fin n → Fin n → Rat
  /-- Diagonal for `P`. -/
  D₀ : Fin n → Rat
  /-- Factor of the bounded-real matrix `M`. -/
  L : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- Diagonal for `M`. -/
  D : Fin n ⊕ Fin m → Rat

namespace BoundedRealCertQ

variable {n m p : Nat}

/-- The bounded-real matrix `StateSpace.brMatrix`, with `AᵀP` and `BᵀP` stored. -/
@[macro_inline]
def brMatrix (G : DLTIQ n m p) (P : Fin n → Fin n → Rat) (g2 : Rat) :
    Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  let AtP := memo (mul (transpose G.A) P)
  let BtP := memo (mul (transpose G.B) P)
  fromBlocks (sub (sub P (mul AtP G.A)) (mul (transpose G.C) G.C))
    (neg (add (mul AtP G.B) (mul (transpose G.C) G.D)))
    (neg (add (mul BtP G.A) (mul (transpose G.D) G.C)))
    (sub (sub (smul g2 one) (mul BtP G.B)) (mul (transpose G.D) G.D))

/-- Validity of a bounded-real certificate for `G`: `StateSpace.BoundedRealCert.Valid`
(`BoundedRealCertQ.valid_iff`). -/
def Valid (G : DLTIQ n m p) (c : BoundedRealCertQ n m) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (brMatrix G c.P c.gamma2) c.L c.D

instance (G : DLTIQ n m p) (c : BoundedRealCertQ n m) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end BoundedRealCertQ

end Englib
