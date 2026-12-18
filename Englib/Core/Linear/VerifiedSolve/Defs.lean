/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Error bounds for approximate solutions of linear systems: definitions

The definitions of `Englib.Core.Linear.VerifiedSolve` that the checker runs (see there for what
they mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace VerifiedSolve

open MatQ

variable {n : Nat}

/-- Every row of `G` has `∑ⱼ |Gᵢⱼ| ≤ q`: the model's `RowSumLe` over `Rat` (`rowSumLeQ_iff`);
written by hand. -/
def RowSumLeQ (G : Fin n → Fin n → Rat) (q : Rat) : Prop := ∀ i, sum (fun j => (G i j).abs) ≤ q

instance (G : Fin n → Fin n → Rat) (q : Rat) : Decidable (RowSumLeQ G q) := by
  unfold RowSumLeQ; infer_instance

/-- `R (f − K v)`: the residual of `v` multiplied by `R`. -/
def residualQ (K R : Fin n → Fin n → Rat) (f v : Fin n → Rat) : Fin n → Rat :=
  mulVec R fun i => f i - mulVec K v i

/-- What a checker of `K u = f` checks, for the answer `v`, the approximate inverse `R`, the
bounds `q` and `ρ` and the limits `lim`: every row of `|1 − R K|` adds up to at most `q < 1`,
every entry of `|R (f − K v)|` is at most `ρ`, and `|vᵢ| + ρ / (1 − q) ≤ limᵢ`
(`solveOk_iff`). -/
def SolveOk (K R : Fin n → Fin n → Rat) (f v : Fin n → Rat) (q ρ : Rat) (lim : Fin n → Rat) :
    Prop :=
  RowSumLeQ (sub one (mul R K)) q ∧ q < 1 ∧ (∀ i, (residualQ K R f v i).abs ≤ ρ) ∧
    ∀ i, (v i).abs + ρ / (1 - q) ≤ lim i

instance (K R : Fin n → Fin n → Rat) (f v : Fin n → Rat) (q ρ : Rat) (lim : Fin n → Rat) :
    Decidable (SolveOk K R f v q ρ lim) := by
  unfold SolveOk; infer_instance

end VerifiedSolve

end Englib
