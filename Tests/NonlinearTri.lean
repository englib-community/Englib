/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: finite elements with a saturating material (`nonlinear-tri-error`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: a unit square of two triangles with `u = 2 x` on its whole edge, which is the exact
solution. The coefficient is 1 at slope 0 and 5 from `s = 4` on, so the flux is `(10, 0)` and the
energy `½ ∫₀⁴ (1 + s) ds = 6`.
-/

open Englib Englib.Run Englib.Cert

namespace Englib.Tests.NonlinearTri

/-- The coefficient: 1 at `s = 0`, 5 from `s = 4` on. -/
def law : SecantLaw := ⟨1, [(4, 5)]⟩

#guard law.val 0 == 1
#guard law.val 2 == 3
#guard law.val 9 == 5
#guard law.energy 4 == 6
#guard law.rises 1
#guard !law.rises 2
-- Seen from any slope, the growth found is at least the least one.
#guard [0, 1, 4, 9].all fun t => decide (law.leastRise ≤ law.best t)
-- A flux that falls: `H` goes from 1 at slope 1 down to 2/5 at slope 2.
#guard !(⟨1, [(1, 1), (4, 1/5)]⟩ : SecantLaw).rises 0

/-- A certificate for the square, with its materials, flows, bound and the rest. -/
def cert (materials flow tol more : String) : String :=
  s!"\{\"kind\":\"nonlinear-tri-error\",\"nodes\":[[0,0],[1,0],[1,1],[0,1]],\
  \"triangles\":[[0,1,2],[0,2,3]],\"materials\":{materials},\"material\":[0,0],\"f\":0,\
  \"u\":[0,2,2,0],\"flow\":{flow},\"fixed\":[[0,0],[0,1],[1,1],[1,2]],\"g\":[[0],[2]],\
  \"tol\":{tol}{more}}"

/-- The materials of the case. -/
def steel : String := "[{\"start\":1,\"knots\":[[4,5]]}]"

/-- The exact flux: 10 to the right. -/
def right : String := "[[0,10,-10],[10,0,-10]]"

/-- The result: passed, or the message. -/
def run (s : String) : Except String Bool := do
  let c ← fromJson? (α := NonlinearTriLit) (← Json.parse s)
  let V ← verifyNonlinearTri c
  return (← verifyEnergyRange c V).isSome

#guard (run (cert steel right "\"1/1000\"" "")) matches .ok false
#guard (run (cert steel right "\"1/1000\"" ",\"energy\":{\"lo\":\"5999/1000\",\"hi\":6}"))
  matches .ok true
-- The range leaves out the true energy.
#guard (run (cert steel right "\"1/1000\"" ",\"energy\":{\"lo\":5,\"hi\":\"5999/1000\"}"))
  matches .error _
-- Another material: the flux is not the one given.
#guard (run (cert "[{\"start\":1,\"knots\":[]}]" right "1" "")) matches .error _
-- A flow that does not balance, a falling flux, and a material that is missing.
#guard (run (cert steel "[[0,10,-10],[10,0,-9]]" "1" "")) matches .error _
#guard (run (cert "[{\"start\":1,\"knots\":[[4,\"1/5\"]]}]" right "1" "")) matches .error _
#guard (run (cert "[]" right "1" "")) matches .error _

end Englib.Tests.NonlinearTri
