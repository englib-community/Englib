/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Linear.Program
public import Englib.Core.Linear.Program

/-!
# Optimal plan certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLPOptimal.near_optimal`.
* `Cert.VerifiedLPOptimal.lower`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- The check, in Mathlib's words. -/
theorem VerifiedLPOptimal.ok' (V : VerifiedLPOptimal) :
    LinearProgram.Feasible (MatQ.asMat V.A) V.b V.x ∧
      LinearProgram.DualFeasible (MatQ.asMat V.A) V.c V.y ∧ V.c ⬝ᵥ V.x - V.b ⬝ᵥ V.y ≤ V.ε := by
  obtain ⟨h1, h2, h3⟩ := V.ok
  simp only [MatQ.dot_eq] at h3
  exact ⟨LinearProgram.feasibleQ_iff.1 h1, LinearProgram.dualFeasibleQ_iff.1 h2, h3⟩

/-- **No plan is cheaper than `x` by more than the gap.** -/
theorem VerifiedLPOptimal.near_optimal (V : VerifiedLPOptimal) {x' : Fin V.n → ℚ}
    (h : LinearProgram.Feasible (MatQ.asMat V.A) V.b x') : V.c ⬝ᵥ V.x ≤ V.c ⬝ᵥ x' + V.ε :=
  LinearProgram.near_optimal V.ok'.2.1 V.ok'.2.2 h

/-- Every plan costs at least `b ⬝ y`. -/
theorem VerifiedLPOptimal.lower (V : VerifiedLPOptimal) {x' : Fin V.n → ℚ}
    (h : LinearProgram.Feasible (MatQ.asMat V.A) V.b x') : V.b ⬝ᵥ V.y ≤ V.c ⬝ᵥ x' :=
  LinearProgram.weak_duality h V.ok'.2.1

end Englib.Cert
