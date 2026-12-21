/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.VarietyReduction
public import Englib.Core.VarietyReduction

/-!
# Variety reduction certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedVarietyReduction.served`.
* `Cert.VerifiedVarietyReduction.card_le`.
* `Cert.VerifiedVarietyReduction.lower_le`.
* `Cert.VerifiedVarietyReduction.near_optimal`.
-/

@[expose] public section

open Finset Englib.VarietyReduction

namespace Englib.Cert

namespace VerifiedVarietyReduction

variable (V : VerifiedVarietyReduction)

/-- **Every use gets a kept type that meets every rule.** -/
theorem served (i : Fin V.d) (k : Fin V.r) :
    V.chosen (V.assign i) = true ∧
      (V.problem.rel k).Holds (V.problem.value (V.assign i) k) (V.problem.need i k) :=
  V.feasible.served i k

/-- At most `K` types are kept. -/
theorem card_le : (univ.filter fun t => V.chosen t).card ≤ V.K := V.feasible.card_le

/-- **No choice of at most `K` types costs less than `lower`.** -/
theorem lower_le {chosen : Fin V.T → Bool} {assign : Fin V.d → Fin V.T}
    (h : V.problem.Feasible V.K chosen assign) : V.lower ≤ V.problem.cost chosen assign :=
  V.problem.lower_le_cost V.dual h

/-- **No choice of at most `K` types is cheaper than this one by more than `cost - lower`.** -/
theorem near_optimal {chosen : Fin V.T → Bool} {assign : Fin V.d → Fin V.T}
    (h : V.problem.Feasible V.K chosen assign) :
    V.cost ≤ V.problem.cost chosen assign + (V.cost - V.lower) := by
  have := V.lower_le h
  linarith

end VerifiedVarietyReduction

end Englib.Cert
