/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Wrench systems: definitions over the rationals

The wrench of `Englib.Mechanical.Statics.Wrench`, and its resultants and equilibrium check over
`Rat` computed without Mathlib, for the checker. The model defines them over any ring with
Mathlib's sums; `Wrench.balancedQ_iff` (there) proves that the two checks agree.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

/-- A force and a moment acting at a point. -/
structure Wrench (K : Type) where
  /-- Point of application. -/
  point : Fin 3 → K
  /-- Force. -/
  force : Fin 3 → K
  /-- Moment (couple). -/
  moment : Fin 3 → K

namespace Wrench

/-- The cross product in `ℚ³`. -/
def cross3Q (a b : Fin 3 → Rat) (k : Fin 3) : Rat :=
  match k with
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- Component `k` of the resultant force `Σ F`. -/
def resultantQ {n : Nat} (ws : Fin n → Wrench Rat) (k : Fin 3) : Rat :=
  (List.ofFn fun i => (ws i).force k).sum

/-- Component `k` of the resultant moment about the point `A`: `Σ ((p − A) × F + M)`. -/
def momentAboutQ {n : Nat} (A : Fin 3 → Rat) (ws : Fin n → Wrench Rat) (k : Fin 3) : Rat :=
  (List.ofFn fun i =>
    cross3Q (fun j => (ws i).point j - A j) (ws i).force k + (ws i).moment k).sum

/-- The wrench system is in equilibrium within `τF` (each component of the resultant force) and
`τM` (each component of the moment about the origin). -/
def BalancedQ {n : Nat} (τF τM : Rat) (ws : Fin n → Wrench Rat) : Prop :=
  (∀ k, (resultantQ ws k).abs ≤ τF) ∧ ∀ k, (momentAboutQ (fun _ => 0) ws k).abs ≤ τM

instance {n : Nat} (τF τM : Rat) (ws : Fin n → Wrench Rat) : Decidable (BalancedQ τF τM ws) := by
  unfold BalancedQ; infer_instance

end Wrench

end Englib
