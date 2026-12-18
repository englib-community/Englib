/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.StateSpace.Defs

/-!
# `H₂` certificates: definitions

The definitions of `Englib.Control.HTwo` and `Englib.Control.HTwo.Continuous` that the checker
runs (see there for what they mean), without their theorems, so that the checker runs them
without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

open MatQ

/-- An `H₂` certificate over `Rat`, for both times: the models' `StateSpace.H2Cert` and
`StateSpace.CTH2Cert` (`H2CertQ.toCert`, `H2CertQ.toCTCert`); written by hand. -/
structure H2CertQ (n : Nat) where
  /-- The output-energy matrix; `V(x) = xᵀ P x`. -/
  P : Fin n → Fin n → Rat
  /-- The claimed bound on the squared `H₂` norm. -/
  nu : Rat
  /-- Factor of `P`. -/
  L₀ : Fin n → Fin n → Rat
  /-- Diagonal for `P`. -/
  D₀ : Fin n → Rat
  /-- Factor of the `H₂` matrix. -/
  L : Fin n → Fin n → Rat
  /-- Diagonal for the `H₂` matrix. -/
  D : Fin n → Rat

namespace H2CertQ

variable {n m p : Nat}

/-- The trace `Σ_i M i i`. Over `Rat`, Mathlib's `Matrix.trace` (`traceQ_eq`); written by
hand. -/
def traceQ (M : Fin n → Fin n → Rat) : Rat := sum fun i => M i i

/-- The `H₂` matrix `P − AᵀPA − CᵀC`. Over `Rat`, the model's `StateSpace.h2Matrix`
(`h2Matrix_eq`); written by hand. -/
def h2Matrix (G : DLTIQ n m p) (P : Fin n → Fin n → Rat) : Fin n → Fin n → Rat :=
  sub (sub P (mul (mul (transpose G.A) P) G.A)) (mul (transpose G.C) G.C)

/-- The continuous `H₂` matrix `−(AᵀP + PA) − CᵀC`. Over `Rat`, the model's
`StateSpace.ctH2Matrix` (`ctH2Matrix_eq`); written by hand. -/
def ctH2Matrix (G : DLTIQ n m p) (P : Fin n → Fin n → Rat) : Fin n → Fin n → Rat :=
  sub (neg (add (mul (transpose G.A) P) (mul P G.A))) (mul (transpose G.C) G.C)

/-- Validity for the discrete-time system `G`: the model's `StateSpace.H2Cert.Valid`
(`valid_iff`); written by hand. -/
def Valid (G : DLTIQ n m p) (c : H2CertQ n) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (h2Matrix G c.P) c.L c.D ∧
    traceQ (add (mul (mul (transpose G.B) c.P) G.B) (mul (transpose G.D) G.D)) ≤ c.nu

instance (G : DLTIQ n m p) (c : H2CertQ n) : Decidable (c.Valid G) := by
  unfold Valid; infer_instance

/-- Validity for the continuous-time system with the matrices of `G` (which must have
`D = 0`): the model's `StateSpace.CTH2Cert.Valid` (`CTValid_iff`); written by hand. -/
def CTValid (G : DLTIQ n m p) (c : H2CertQ n) : Prop :=
  PSDCert c.P c.L₀ c.D₀ ∧ PSDCert (ctH2Matrix G c.P) c.L c.D ∧
    traceQ (mul (mul (transpose G.B) c.P) G.B) ≤ c.nu ∧ Same G.D fun _ _ => 0

instance (G : DLTIQ n m p) (c : H2CertQ n) : Decidable (c.CTValid G) := by
  unfold CTValid; infer_instance

end H2CertQ

end Englib
