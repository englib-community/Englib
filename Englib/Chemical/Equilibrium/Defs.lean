/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Chemical equilibrium: definitions

The definitions of `Englib.Chemical.Equilibrium` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400408`
-/

@[expose] public section

namespace Englib

namespace Equilibrium

/-- Claim: the extent at equilibrium lies between `lo` and `hi`. -/
structure Bracket (n : Nat) where
  /-- Concentrations at the start. -/
  start : Fin n → Rat
  /-- Number of each reactant. -/
  reactant : Fin n → Nat
  /-- Number of each product. -/
  product : Fin n → Nat
  /-- Equilibrium constant. -/
  constant : Rat
  /-- Lowest extent. -/
  lo : Rat
  /-- Highest extent. -/
  hi : Rat

end Equilibrium

end Englib

namespace Englib

namespace Equilibrium

variable {n : Nat}

/-- Concentrations at the extent `x`: start `s`, reactants `-u` and products `v` per reaction.
Over `Rat`, the model's `amount` (`amountQ_eq`). -/
def amountQ (s : Fin n → Rat) (u v : Fin n → Nat) (x : Rat) (i : Fin n) : Rat :=
  s i + (v i - u i) * x

/-- Products minus `k` times reactants, with their powers.
Over `Rat`, the model's `residual` (`residualQ_eq`). -/
def residualQ (s : Fin n → Rat) (u v : Fin n → Nat) (k x : Rat) : Rat :=
  (List.ofFn fun i => amountQ s u v x i ^ v i).prod - k *
      (List.ofFn fun i => amountQ s u v x i ^ u i).prod

namespace Bracket

variable (c : Bracket n)

/-- The inputs are in their meaning. Over `Rat`, the model's `Sound` (`SoundQ_eq`). -/
def SoundQ : Prop :=
  0 < c.constant ∧ c.lo ≤ c.hi ∧ (∀ i, c.reactant i = 0 ∨ c.product i = 0) ∧
    (∀ i, 0 ≤ amountQ c.start c.reactant c.product c.lo i) ∧
    ∀ i, 0 ≤ amountQ c.start c.reactant c.product c.hi i

instance decidableSoundQ : Decidable c.SoundQ := by unfold SoundQ; infer_instance

/-- **Exact check.** Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop :=
  c.SoundQ ∧ residualQ c.start c.reactant c.product c.constant c.lo < 0 ∧
    0 < residualQ c.start c.reactant c.product c.constant c.hi

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ; infer_instance

variable {c}

end Bracket

end Equilibrium

end Englib
