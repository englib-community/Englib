/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: a conductivity that depends on the temperature (`nonlinear-tet-error`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: one tetrahedron with `u = x` on its whole surface and a conductivity that grows from 1 at
`u = 0` to 6/5 at `u = 1`. The exact average of `u` would be 1/4 with a constant conductivity; here
it is close to that.
-/

open Englib Englib.Run Englib.Cert

namespace Englib.Tests.NonlinearTet

/-- The conductivity: 1 up to 0, 3 from 2 on, and a bend at 1. -/
def law : ValueLaw := ⟨(0, 1), [(1, 3/2), (2, 3)]⟩

#guard law.val (-5) == 1
#guard law.val (1/2) == 5/4
#guard law.val 1 == 3/2
#guard law.val 9 == 3
#guard leastOf law == 1
#guard steepestOf law == 3/2
#guard law.ok 1
#guard !law.ok 2
#guard law.gentle (3/2)
#guard !law.gentle 1
-- On `[0, 1]` the curve is the line `1 + u/2`; up to `2` it is not.
#guard law.near 0 1 1 (1/2) 0
#guard !law.near 0 2 1 (1/2) (1/2)
#guard law.near 0 2 1 (1/2) 1
#guard law.bends (1/2) 1
#guard !law.bends (1/2) (1/4)

/-- A certificate for the tetrahedron, with its materials, second field, `kept`, bound, and the ends
of the range. -/
def cert (materials second kept tol ends : String) : String :=
  s!"\{\"kind\":\"nonlinear-tet-error\",\"nodes\":[[0,0,0],[1,0,0],[0,1,0],[0,0,1]],\
  \"tetrahedra\":[[0,1,2,3]],\"materials\":{materials},\"material\":[0],\"f\":0,\
  \"u\":[0,1,0,0],\"flow\":[[\"21/40\",\"-21/40\",0,0]],\"second\":[{second}],\"kept\":{kept},\
  \"fixed\":[\{\"faces\":[[0,0],[0,1],[0,2],[0,3]],\"value\":0,\"slope\":[1,0,0]}],\"tol\":{tol},\
  \"goal\":\{\"weight\":[6],\"z\":[0,0,0,0],\"flow\":[[\"-1/4\",\"-1/4\",\"-1/4\",\"-1/4\"]],\
  \"turn\":[0],\"share\":[0,0],\"tol\":\"3/10\",{ends}}}"

/-- The materials of the case. -/
def grows : String := "[[[0,1],[1,\"6/5\"]]]"

/-- A second field that is enough. -/
def enough : String := "[\"1/120\",\"1/120\",\"1/120\",\"1/120\"]"

/-- A range that is wide enough. -/
def ends : String := "\"lo\":\"6/25\",\"hi\":\"13/50\""

/-- The result: passed, or the message. -/
def run (s : String) : Except String Bool := do
  let c ← fromJson? (α := NonlinearTetLit) (← Json.parse s)
  let V ← verifyNonlinearTet c
  return (← verifyNonlinearTetGoal c V).isSome

#guard (run (cert grows enough "\"17/20\"" "\"1/50\"" ends)) matches .ok true
-- A range that is too narrow, and a bound that is too small.
#guard (run (cert grows enough "\"17/20\"" "\"1/50\"" "\"lo\":\"1/4\",\"hi\":\"13/50\""))
  matches .error _
#guard (run (cert grows enough "\"17/20\"" "\"1/100\"" ends)) matches .error _
-- A second field that does not pay, and too much kept.
#guard (run (cert grows "[0,0,0,0]" "\"17/20\"" "\"1/50\"" ends)) matches .error _
#guard (run (cert grows enough "\"99/100\"" "\"1/50\"" ends)) matches .error _
#guard (run (cert grows enough "1" "\"1/50\"" ends)) matches .error _
-- Materials: none, one that does not conduct, and points that go back.
#guard (run (cert "[]" enough "\"17/20\"" "\"1/50\"" ends)) matches .error _
#guard (run (cert "[[[0,1],[1,0]]]" enough "\"17/20\"" "\"1/50\"" ends)) matches .error _
#guard (run (cert "[[[1,1],[0,\"6/5\"]]]" enough "\"17/20\"" "\"1/50\"" ends)) matches .error _

end Englib.Tests.NonlinearTet
