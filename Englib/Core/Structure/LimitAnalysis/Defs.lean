/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs

/-!
# Limit analysis of frames and trusses: definitions

The definitions of `Englib.Core.Structure.LimitAnalysis` that the checker runs (see there for
what they mean), over `Rat` and without its theorems, so that the checker runs them without
Mathlib.
-/

@[expose] public section

namespace Englib

namespace LimitAnalysis

open MatQ

variable {d m : Nat}

/-- Statically admissible, `A s = μ p` and `|sₖ| ≤ cₖ` for every member: the model's `Static`
over `Rat` (`staticQ_iff`); written by hand. -/
def StaticQ (A : Fin d → Fin m → Rat) (c : Fin m → Rat) (p : Fin d → Rat) (μ : Rat)
    (s : Fin m → Rat) : Prop :=
  (∀ i, mulVec A s i = μ * p i) ∧ ∀ k, (s k).abs ≤ c k

instance (A : Fin d → Fin m → Rat) (c : Fin m → Rat) (p : Fin d → Rat) (μ : Rat)
    (s : Fin m → Rat) : Decidable (StaticQ A c p μ s) := by
  unfold StaticQ; infer_instance

/-- Plastic dissipation of the mechanism `v`, `∑ cₖ |(Aᵀ v)ₖ|`: the model's `dissipation` over
`Rat` (`dissipationQ_eq`); written by hand. -/
def dissipationQ (A : Fin d → Fin m → Rat) (c : Fin m → Rat) (v : Fin d → Rat) : Rat :=
  sum fun k => c k * (mulVec (transpose A) v k).abs

end LimitAnalysis

end Englib
