/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.Lyapunov.Discrete.Defs
public import Englib.Core.Dynamics.StateSpace.Defs

/-!
# Switching slowly enough: dwell time: definitions

The definitions of `Englib.Core.Dynamics.Lyapunov.DwellTime` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

section Count

variable {μ : Type} [DecidableEq μ]

/-- **Dwell time** `τ`: any two switches (`s (j + 1) ≠ s j`) are at least `τ` steps apart. -/
def HasDwellTime (s : Nat → μ) (τ : Nat) : Prop :=
  ∀ j i, s (j + 1) ≠ s j → s (i + 1) ≠ s i → j < i → j + τ ≤ i

end Count

end Englib

namespace Englib

section Count

variable {μ : Type} [DecidableEq μ]

/-- The number of switches of `s` before step `k`: the `j < k` with `s (j + 1) ≠ s j`.
Over `Rat`, the model's `switchCount` (`switchCountQ_eq`). -/
def switchCountQ (s : Nat → μ) (k : Nat) : Nat :=
  (List.ofFn fun (j : Fin k) => (fun j : Nat => if s (j + 1) ≠ s j then 1 else 0) j).sum

end Count

end Englib

namespace Englib

namespace StateSpace

/-- A dwell-time certificate over `Rat` for `m` modes of `n` states: the model's
`DwellTimeCert` (`DwellTimeCertQ.toCert`); written by hand. -/
structure DwellTimeCertQ (m n : Nat) where
  /-- The Lyapunov matrix of each mode; `V_m(x) = xᵀ P_m x`. -/
  P : Fin m → Fin n → Fin n → Rat
  /-- Lower bound: `V_m(x) ≥ ε ‖x‖²`. -/
  eps : Rat
  /-- Contraction per step in every mode: `V_m(A_m x) ≤ λ V_m(x)`. -/
  lam : Rat
  /-- Cost of a switch: `V_{m'} ≤ jump · V_m`. -/
  jump : Rat
  /-- The dwell time `τ` (in steps). -/
  dwell : Nat
  /-- Factors of `P_m − ε I`. -/
  L₁ : Fin m → Fin n → Fin n → Rat
  /-- Diagonals for `P_m − ε I`. -/
  D₁ : Fin m → Fin n → Rat
  /-- Factors of `λ P_m − A_mᵀ P_m A_m`. -/
  L₂ : Fin m → Fin n → Fin n → Rat
  /-- Diagonals for `λ P_m − A_mᵀ P_m A_m`. -/
  D₂ : Fin m → Fin n → Rat
  /-- Factors of `jump · P_m − P_{m'}` (from `m` to `m'`). -/
  L₃ : Fin m → Fin m → Fin n → Fin n → Rat
  /-- Diagonals for `jump · P_m − P_{m'}`. -/
  D₃ : Fin m → Fin m → Fin n → Rat

namespace DwellTimeCertQ

/-- `λ P − Aᵀ P A`. -/
def decayMatrix {n : Nat} (A P : Fin n → Fin n → Rat) (lam : Rat) : Fin n → Fin n → Rat :=
  MatQ.sub (MatQ.smul lam P) (MatQ.mul (MatQ.mul (MatQ.transpose A) P) A)

/-- Validity of a dwell-time certificate for the modes `A`: the model's `DwellTimeCert.Valid`
(`DwellTimeCertQ.valid_iff`); written by hand. -/
def Valid {m n : Nat} (A : Fin m → Fin n → Fin n → Rat) (c : DwellTimeCertQ m n) : Prop :=
  0 < c.eps ∧ 0 ≤ c.lam ∧ c.lam ≤ 1 ∧ 1 ≤ c.jump ∧ 0 < c.dwell ∧
    c.jump * c.lam ^ c.dwell < 1 ∧
    (∀ j, MatQ.PSDCert (MatQ.sub (c.P j) (MatQ.smul c.eps MatQ.one)) (c.L₁ j) (c.D₁ j)) ∧
    (∀ j, MatQ.PSDCert (decayMatrix (A j) (c.P j) c.lam) (c.L₂ j) (c.D₂ j)) ∧
    ∀ a b, a ≠ b → MatQ.PSDCert (MatQ.sub (MatQ.smul c.jump (c.P a)) (c.P b)) (c.L₃ a b) (c.D₃ a b)

instance {m n : Nat} (A : Fin m → Fin n → Fin n → Rat) (c : DwellTimeCertQ m n) :
    Decidable (c.Valid A) := by
  unfold Valid; infer_instance

end DwellTimeCertQ

end StateSpace

end Englib
