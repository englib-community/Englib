/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Optimal control (LQR)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Optimal control (LQR) -/

/-- `x[k+1] = x[k] + u[k]`, no outputs. -/
def walkPlant : StateSpace ℚ (Fin 1) (Fin 1) (Fin 0) := ⟨!![1], !![1], 0, 0⟩

/-- For the cost `Σ x² + u²` the best cost is `φ x₀²` (`φ` the golden ratio, irrational) with
the gain `−1/φ`. The gain `−3/5` costs `34/21 x₀²` (closed loop `2/5`); `Pl = 8/5 < φ` is a
lower bound, so the gain is within `1 + 1/84` of the best. -/
def walkLQR : StateSpace.LQRCert (Fin 1) (Fin 1) ℚ where
  F := !![-3/5]
  P := !![34/21]
  Pl := !![8/5]
  gap := 1/84
  L₀ := !![1]
  D₀ := ![34/21]
  LU := !![1]
  DU := ![0]
  LL := Matrix.fromBlocks !![1] 0 !![8/5] !![1]
  DL := Sum.elim ![1] ![1/25]
  LG := !![1]
  DG := ![0]

/-- Kernel-checked validity. -/
theorem walkLQR_valid : walkLQR.Valid walkPlant !![1] !![1] := by decide +kernel

/-- A smaller gap is refused. -/
example : ¬ ({ walkLQR with gap := 1/85 } : StateSpace.LQRCert (Fin 1) (Fin 1) ℚ).Valid
    walkPlant !![1] !![1] := by decide +kernel

/-- A lower bound above the best cost (`5/3 > φ`) is refused. -/
example : ¬ ({ walkLQR with Pl := !![5/3] } : StateSpace.LQRCert (Fin 1) (Fin 1) ℚ).Valid
    walkPlant !![1] !![1] := by decide +kernel

end Englib.Tests
