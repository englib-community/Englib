/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Compliance (an invented rule, for the test only)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Compliance (an invented rule, for the test only) -/

/-- A reference to the invented rule. -/
def testRef (clause : String) : RuleRef :=
  ⟨"Englib tests", "invented", "1", clause, .none, .standard⟩

/-- Cases `(height, inspected)`: above 10, the height is limited to 20 and an
inspection is required. -/
def testRule : Rule (Nat × Prop) := ⟨[
  ⟨testRef "1", fun c => 10 < c.1, fun c => c.1 ≤ 20⟩,
  ⟨testRef "2", fun c => 10 < c.1, fun c => c.2⟩]⟩

/-- The height is checked; the inspection is left to evidence. -/
theorem testRule_given (p : Prop) : testRule.CompliesGiven [testRef "2"] (15, p) := by
  simp [Rule.CompliesGiven, testRule, testRef]

/-- With evidence of the inspection, the case complies. -/
example (p : Prop) (hp : p) : testRule.Complies (15, p) :=
  (testRule_given p).complies (by simp [testRule, testRef, hp])

/-- Too high: no evidence can help. -/
example (p : Prop) : ¬ testRule.Complies (30, p) := by
  simp [Rule.Complies, testRule]

end Englib.Tests
