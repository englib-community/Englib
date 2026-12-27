/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.StateSpace.Defs

/-!
# Linear-quadratic regulator certificates: definitions

The certificate of `Englib.Control.LQR` (see there for what it means) over `Rat`, with `n`
states and `m` inputs, without Mathlib, so that the checker runs it. `Englib.Control.LQR`
proves that it is the model's (`LQRCertQ.valid_iff`).

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

/-- An LQR certificate over `Rat`: `StateSpace.LQRCert` (`LQRCertQ.toCert`). -/
structure LQRCertQ (n m : Nat) where
  /-- The gain: the command is `u = F x`. -/
  F : Fin m → Fin n → Rat
  /-- Upper bound: the cost of `F` from `x` is at most `xᵀ P x`. -/
  P : Fin n → Fin n → Rat
  /-- Lower bound: no input sequence costs less than `xᵀ Pl x` (with its end state). -/
  Pl : Fin n → Fin n → Rat
  /-- The claimed gap `δ`: the cost of `F` is at most `1 + δ` times the best. -/
  gap : Rat
  /-- Factor of `P`. -/
  L₀ : Fin n → Fin n → Rat
  /-- Diagonal for `P`. -/
  D₀ : Fin n → Rat
  /-- Factor of the upper-bound matrix. -/
  LU : Fin n → Fin n → Rat
  /-- Diagonal for the upper-bound matrix. -/
  DU : Fin n → Rat
  /-- Factor of the lower-bound matrix (states, then inputs). -/
  LL : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- Diagonal for the lower-bound matrix. -/
  DL : Fin n ⊕ Fin m → Rat
  /-- Factor of `(1 + gap) Pl − P`. -/
  LG : Fin n → Fin n → Rat
  /-- Diagonal for `(1 + gap) Pl − P`. -/
  DG : Fin n → Rat

namespace LQRCertQ

variable {n m p : Nat}

/-- The upper-bound matrix `P − (A + BF)ᵀ P (A + BF) − Q − Fᵀ R F` (`StateSpace.lqrUpperMatrix`),
with `A + BF` and `(A + BF)ᵀ P` stored. -/
@[macro_inline]
def upperMatrix (G : DLTIQ n m p) (Q : Fin n → Fin n → Rat) (R : Fin m → Fin m → Rat)
    (F : Fin m → Fin n → Rat) (P : Fin n → Fin n → Rat) : Fin n → Fin n → Rat :=
  let K := memo (add G.A (mul G.B F))
  let KtP := memo (mul (transpose K) P)
  sub (sub (sub P (mul KtP K)) Q) (mul (memo (mul (transpose F) R)) F)

/-- The lower-bound matrix `[[Q + AᵀPA − P, AᵀPB], [BᵀPA, R + BᵀPB]]`
(`StateSpace.lqrLowerMatrix`), with `AᵀP` and `BᵀP` stored. -/
@[macro_inline]
def lowerMatrix (G : DLTIQ n m p) (Q : Fin n → Fin n → Rat) (R : Fin m → Fin m → Rat)
    (P : Fin n → Fin n → Rat) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
  let AtP := memo (mul (transpose G.A) P)
  let BtP := memo (mul (transpose G.B) P)
  fromBlocks (sub (add Q (mul AtP G.A)) P) (mul AtP G.B) (mul BtP G.A) (add R (mul BtP G.B))

/-- Validity of an LQR certificate for `G`, `Q`, `R`: `StateSpace.LQRCert.Valid`
(`LQRCertQ.valid_iff`). -/
def Valid (G : DLTIQ n m p) (Q : Fin n → Fin n → Rat) (R : Fin m → Fin m → Rat)
    (c : LQRCertQ n m) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (upperMatrix G Q R c.F c.P) c.LU c.DU ∧
    PSDCert (lowerMatrix G Q R c.Pl) c.LL c.DL ∧
    PSDCert (sub (smul (1 + c.gap) c.Pl) c.P) c.LG c.DG ∧ 0 ≤ c.gap

instance (G : DLTIQ n m p) (Q : Fin n → Fin n → Rat) (R : Fin m → Fin m → Rat)
    (c : LQRCertQ n m) : Decidable (c.Valid G Q R) := by
  unfold Valid; infer_instance

end LQRCertQ

end Englib
