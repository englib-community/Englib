/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Discounted cash flow

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Discounted cash flow -/

/-- Invest 100, receive 60 twice: IRR ≈ 13.07 %. -/
def smallProject : Fin 3 → ℚ := ![-100, 60, 60]

example : Conventional smallProject := by decide +kernel
example : 0 < npv (1/10 : ℚ) smallProject ∧ npv (3/20 : ℚ) smallProject < 0 := by decide +kernel

/-- Hence an IRR lies between 10 % and 15 % (over `ℝ`); it is unique by
`Conventional.irr_unique`. -/
example : ∃ r ∈ Set.Ioo (1/10 : ℝ) (3/20), npv r (fun t => (smallProject t : ℝ)) = 0 := by
  refine exists_irr _ (by norm_num) (by norm_num) ?_ ?_
  · have := npv_cast (1/10) smallProject; push_cast at this; rw [this]
    exact_mod_cast (by decide +kernel : (0 : ℚ) < npv (1/10) smallProject)
  · have := npv_cast (3/20) smallProject; push_cast at this; rw [this]
    exact_mod_cast (by decide +kernel : npv (3/20 : ℚ) smallProject < 0)

/-- The JSON checker agrees. -/
def smallProjectJson : String :=
  "{\"kind\":\"cash-flow\",\"cashflows\":[{\"num\":-100,\"den\":1},{\"num\":60,\"den\":1}," ++
  "{\"num\":60,\"den\":1}],\"discountRate\":{\"num\":1,\"den\":25}," ++
  "\"irrBracket\":[{\"num\":1,\"den\":10},{\"num\":3,\"den\":20}]}"

#guard (match Cert.verifyCashFlowJson smallProjectJson with
  | .ok V => V.conventional && V.bracket.isSome | .error _ => false)
-- A bracket above the IRR is rejected.
#guard (Cert.verifyCashFlowJson (smallProjectJson.replace "{\"num\":1,\"den\":10}"
  "{\"num\":7,\"den\":50}") matches .error _)

end Englib.Tests
