/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Control: discrete LTI

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Control: discrete LTI -/

/-- Discretised double integrator (unit step) over `ℤ`. -/
def dblInt : DLTI ℤ 2 1 1 where
  A := !![1, 1; 0, 1]
  B := !![0; 1]
  C := !![1, 0]
  D := 0

/-- Unforced: from `(0, 1)` the position grows by 1 per step. -/
example : dblInt.traj ![0, 1] 0 3 = ![3, 1] := by decide +kernel

/-- The closed form `A^k x₀` matches the simulated free response. -/
example : dblInt.traj ![0, 1] 0 3 = (dblInt.A ^ 3).mulVec ![0, 1] :=
  dblInt.traj_zero_input _ _

/-- Series connection: types force the inner dimension to match (1 = 1 here). -/
example : StateSpace ℤ (Fin 2 ⊕ Fin 2) (Fin 1) (Fin 1) := StateSpace.series dblInt dblInt

/-- Output feedback `u = -y + v` around the double integrator. -/
example : (dblInt.outputFeedback !![-1]).A = !![1, 1; -1, 1] := by decide +kernel

/-- A plant whose output also reads the input directly: `y = x₀ + u` (`D = 1`). -/
def dblIntD : DLTI ℤ 2 1 1 := { dblInt with D := !![1] }

/-- With `u = 2 y + v`, the loop equation `y = x₀ + 2 y + v` gives `y = -x₀ - v`: the inverse
of `1 - D K = -1` is `M = -1`. -/
example : (1 - dblIntD.D * !![2]) * !![-1] = 1 := by decide +kernel

/-- The closed loop: output `y = -x₀ - v`, and the plant gets `u = -2 x₀ - v`. -/
example : let L := dblIntD.outputFeedbackWith !![2] !![-1]
    L.A = !![1, 1; -2, 1] ∧ L.B = !![0; -1] ∧ L.C = !![-1, 0] ∧ L.D = !![-1] := by
  decide +kernel

open Matrix in
/-- The closed loop solves the loop equation (by `outputFeedbackWith_output`). -/
example (x : Fin 2 → ℤ) (v : Fin 1 → ℤ) :
    (dblIntD.outputFeedbackWith !![2] !![-1]).output x v =
      dblIntD.output x (!![2] *ᵥ (dblIntD.outputFeedbackWith !![2] !![-1]).output x v + v) :=
  StateSpace.outputFeedbackWith_output _ _ _ (by decide +kernel) x v

/-- A controller with a running sum `z` that also passes its input through, times 2:
`z ← z + y`, output `z + 2 y` (`D = 2`). -/
def sumCtl : DLTI ℤ 1 1 1 := { A := !![1], B := !![1], C := !![1], D := !![2] }

/-- The cart `dblIntD` and `sumCtl` in a loop, `u = (controller output) + v`: the loop equation
`u = z + 2 (p + u) + v` gives `u = -2 p - z - v`, since `1 - D₂ D₁ = -1` has inverse `N = -1`.
So the cart's output is `-p - z - v`, its speed gains `-2 p - z - v`, and `z` becomes `-p - v`. -/
example : (1 - sumCtl.D * dblIntD.D) * !![-1] = 1 := by decide +kernel

example : let L := StateSpace.feedback dblIntD sumCtl !![-1]
    L.A = Matrix.fromBlocks !![1, 1; -2, 1] !![0; -1] !![-1, 0] !![0] ∧
      L.B = Matrix.fromRows !![0; -1] !![-1] ∧ L.C = Matrix.fromCols !![-1, 0] !![-1] ∧
      L.D = !![-1] := by
  decide +kernel

/-- The loop input solves the loop equation (by `feedback_loop`). -/
example (p : Fin 2 → ℤ) (z v : Fin 1 → ℤ) :
    StateSpace.feedbackInput dblIntD sumCtl !![-1] p z v =
      sumCtl.output z (dblIntD.output p (StateSpace.feedbackInput dblIntD sumCtl !![-1] p z v))
        + v :=
  StateSpace.feedback_loop _ _ _ (by decide +kernel) p z v

end Englib.Tests
