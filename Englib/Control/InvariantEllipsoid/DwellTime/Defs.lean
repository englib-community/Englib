/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.StateSpace.Defs
public import Englib.Core.MatQ.Defs
public import Englib.Control.InvariantEllipsoid.Defs
public import Englib.Core.Dynamics.Lyapunov.DwellTime.Defs

/-!
# Dwell time with disturbances: a bound on the state: definitions

The definitions of `Englib.Control.InvariantEllipsoid.DwellTime` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

section Age

variable {μ : Type} [DecidableEq μ]

/-- The steps since the last switch of `s` before step `k`; before the first switch it counts
from `τ`, as if the first mode had already lasted `τ` steps. -/
def switchAge (s : Nat → μ) (τ : Nat) : Nat → Nat
  | 0 => τ
  | k + 1 => if s (k + 1) ≠ s k then 0 else switchAge s τ k + 1

end Age

end Englib

namespace Englib

namespace StateSpace

/-- A dwell-time certificate with disturbances over `Rat`, for `r` modes of `n` states and `m`
disturbance inputs: the model's `DisturbedDwellCert` (`DisturbedDwellCertQ.toCert`); written
by hand. -/
structure DisturbedDwellCertQ (r n m : Nat) where
  /-- The Lyapunov matrix of each mode; `V_m(x) = xᵀ P_m x`. -/
  P : Fin r → Fin n → Fin n → Rat
  /-- Lower bound: `V_m(x) ≥ ε ‖x‖²`. -/
  eps : Rat
  /-- Decay per step in every mode. -/
  lam : Rat
  /-- Weight of the disturbance. -/
  kappa : Rat
  /-- Bound on `|w|²` at each step. -/
  mu : Rat
  /-- Cost of a switch: `V_{m'} ≤ jump · V_m`. -/
  jump : Rat
  /-- The level `ℓ`: from `V ≤ ℓ`, `V` stays below `jump · ℓ`. -/
  level : Rat
  /-- The dwell time `τ` (in steps). -/
  dwell : Nat
  /-- Factors of `P_m − ε I`. -/
  L₁ : Fin r → Fin n → Fin n → Rat
  /-- Diagonals for `P_m − ε I`. -/
  D₁ : Fin r → Fin n → Rat
  /-- Factors of each mode's invariance matrix. -/
  L : Fin r → Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat
  /-- Diagonals for each mode's invariance matrix. -/
  D : Fin r → Fin n ⊕ Fin m → Rat
  /-- Factors of `jump · P_m − P_{m'}`. -/
  L₃ : Fin r → Fin r → Fin n → Fin n → Rat
  /-- Diagonals for `jump · P_m − P_{m'}`. -/
  D₃ : Fin r → Fin r → Fin n → Rat

namespace DisturbedDwellCertQ

/-- Validity of a dwell-time certificate with disturbances for the modes `G`: the model's
`DisturbedDwellCert.Valid` (`DisturbedDwellCertQ.valid_iff`); written by hand. -/
def Valid {r n m : Nat} (G : Fin r → DLTIQ n m m) (c : DisturbedDwellCertQ r n m) : Prop :=
  0 < c.eps ∧ 0 ≤ c.lam ∧ c.lam < 1 ∧ 1 ≤ c.jump ∧ 0 < c.dwell ∧ 0 ≤ c.kappa ∧ 0 ≤ c.mu ∧
    0 < c.level ∧ c.jump * c.lam ^ c.dwell ≤ 1 ∧
    c.kappa * c.mu ≤ (1 - c.lam) * (1 - c.jump * c.lam ^ c.dwell) * c.level ∧
    (∀ j, MatQ.PSDCert (MatQ.sub (c.P j) (MatQ.smul c.eps MatQ.one)) (c.L₁ j) (c.D₁ j)) ∧
    (∀ j, MatQ.PSDCert (InvariantEllipsoidCertQ.invMatrix (G j) (c.P j) c.lam c.kappa) (c.L j)
      (c.D j)) ∧
    ∀ a b, a ≠ b → MatQ.PSDCert (MatQ.sub (MatQ.smul c.jump (c.P a)) (c.P b)) (c.L₃ a b) (c.D₃ a b)

instance {r n m : Nat} (G : Fin r → DLTIQ n m m) (c : DisturbedDwellCertQ r n m) :
    Decidable (c.Valid G) := by
  unfold Valid; infer_instance

end DisturbedDwellCertQ

end StateSpace

end Englib
