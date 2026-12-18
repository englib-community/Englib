/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Linear programs: definitions

The definitions of `Englib.Core.Linear.Program` that the checker runs (see there for what they
mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace LinearProgram

open MatQ

variable {m n : Nat}

/-- The plan `x` meets the constraints, `A x ≥ b` and `x ≥ 0`: the model's `Feasible` over `Rat`
(`feasibleQ_iff`); written by hand. -/
def FeasibleQ (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (x : Fin n → Rat) : Prop :=
  (∀ i, b i ≤ mulVec A x i) ∧ ∀ j, 0 ≤ x j

instance (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (x : Fin n → Rat) :
    Decidable (FeasibleQ A b x) := by
  unfold FeasibleQ; infer_instance

/-- The prices `y` are valid, `y ≥ 0` and `yᵀ A ≤ c`: the model's `DualFeasible` over `Rat`
(`dualFeasibleQ_iff`); written by hand. -/
def DualFeasibleQ (A : Fin m → Fin n → Rat) (c : Fin n → Rat) (y : Fin m → Rat) : Prop :=
  (∀ j, mulVec (transpose A) y j ≤ c j) ∧ ∀ i, 0 ≤ y i

instance (A : Fin m → Fin n → Rat) (c : Fin n → Rat) (y : Fin m → Rat) :
    Decidable (DualFeasibleQ A c y) := by
  unfold DualFeasibleQ; infer_instance

end LinearProgram

end Englib
