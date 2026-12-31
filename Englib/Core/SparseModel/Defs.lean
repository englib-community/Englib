/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Sparse models from data: definitions

The definitions of `Englib.Core.SparseModel` that the checker runs (see there for what they
mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace SparseModel

/-- Sum of a finite family of rationals (the model's `∑`). -/
def sumQ {n : Nat} (f : Fin n → Rat) : Rat := (List.ofFn f).sum

/-- A fitting problem: `N` data points, `p` candidate terms. `theta j i` is the value of term
`i` at point `j`, `y j` the measured value there, and `eps` the tolerance. -/
structure Problem (N p : Nat) where
  /-- Value of every term at every point. -/
  theta : Fin N → Fin p → Rat
  /-- Measured values. -/
  y : Fin N → Rat
  /-- Tolerance. -/
  eps : Rat

variable {N p : Nat}

namespace Problem

variable (P : Problem N p)

/-- The model with coefficients `ξ` at point `j`: `∑ᵢ theta j i ξ i`. -/
def value (ξ : Fin p → Rat) (j : Fin N) : Rat := sumQ fun i => P.theta j i * ξ i

/-- The model with coefficients `ξ` is within the tolerance at every point. -/
def Fits (ξ : Fin p → Rat) : Prop := ∀ j, (P.value ξ j - P.y j).abs ≤ P.eps

instance (ξ : Fin p → Rat) : Decidable (P.Fits ξ) := by unfold Fits; infer_instance

/-- Weights `w` on some points (a point may appear several times) prove that no model using
only the terms of `U` fits: they are orthogonal to every term of `U`, and
`∑ w y > eps ∑ |w|` (a Farkas certificate). -/
def Excludes (U : List (Fin p)) (w : List (Fin N × Rat)) : Prop :=
  (∀ i ∈ U, (w.map fun e => e.2 * P.theta e.1 i).sum = 0) ∧
    P.eps * (w.map fun e => e.2.abs).sum < (w.map fun e => e.2 * P.y e.1).sum

instance (U : List (Fin p)) (w : List (Fin N × Rat)) : Decidable (P.Excludes U w) := by
  unfold Excludes; infer_instance

end Problem

/-- Some set of `us` contains every element of `s`. -/
def coveredBy (us : List (List (Fin p))) (s : List (Fin p)) : Bool :=
  us.any fun U => s.all fun x => U.contains x

/-- Every set made of `chosen` and at most `need` elements of `cand` is contained in a set of
`us` (`allCovered_spec`). A subtree whose largest set is covered is skipped. -/
def allCovered (us : List (List (Fin p))) : List (Fin p) → List (Fin p) → Nat → Bool
  | chosen, [], _ => coveredBy us chosen
  | chosen, c :: cs, need =>
    coveredBy us (chosen ++ c :: cs) ||
      (allCovered us chosen cs need &&
        (need == 0 || allCovered us (c :: chosen) cs (need - 1)))

/-- The terms of the model `ξ`: those with a coefficient that is not zero. -/
def support (ξ : Fin p → Rat) : List (Fin p) := (List.finRange p).filter fun i => ξ i != 0

end SparseModel

end Englib
