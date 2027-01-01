/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: finite elements on tetrahedra (`tet-error`, `elastic-tet-error`,
`tet-heat-error`), and fractions

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: the tetrahedron with corners `(0,0,0)`, `(1,0,0)`, `(0,1,0)`, `(0,0,1)` and `a = 1`,
`f = 0`. The exact solution is `u = x`, given on the three faces through the origin; its slope
`(1, 0, 0)` sends `1/2` out through face 0 and takes `1/2` in through face 1 (area 1/2), so any
bound above 0 is proved.
-/

open Englib.Cert

namespace Englib.Tests.Tet

/-- The error of a refused certificate (empty if it passes). -/
def error (s : String) : String := match verifyTetErrorJson s with
  | .ok _ => ""
  | .error e => e

/-- A certificate for the tetrahedron: node values, flows, corners, and more fields. -/
def cert (u : String := "[0,1,0,0]") (flow : String := "[[\"1/2\",\"-1/2\",0,0]]")
    (corners : String := "[0,1,2,3]") (inflow : String := "\"1/2\"") (more : String := "") :
    String :=
  s!"\{\"kind\":\"tet-error\",\"nodes\":[[0,0,0],[1,0,0],[0,1,0],[0,0,1]],\
  \"tetrahedra\":[{corners}],\"a\":1,\"f\":0,\"u\":{u},\"flow\":{flow},\
  \"fixed\":[\{\"faces\":[[0,1],[0,2],[0,3]],\"value\":0,\"slope\":[1,0,0]}],\
  \"inflow\":[\{\"face\":[0,0],\"value\":{inflow}}],\"tol\":\"1/1000\"{more}}"

#guard error cert = ""
-- a flow that differs from the given inflow, does not balance, or a wrong solution
#guard error (cert (inflow := "\"1/3\"")) ≠ ""
#guard error (cert (flow := "[[\"1/2\",0,0,0]]")) ≠ ""
#guard error (cert (u := "[0,2,0,0]")) ≠ ""
-- balanced, but far from the slope of `u`: the bound is too small
#guard error (cert (flow := "[[\"1/2\",0,\"-1/2\",0]]")) ≠ ""
-- corners in the wrong order
#guard error (cert (corners := "[1,0,2,3]")) ≠ ""

/-! ### A face in the air -/

/-- The same tetrahedron, with face 0 in air at `outside`. -/
def airCert (outside : String) (tol : String) (h : String := "1000000") : String :=
  s!"\{\"kind\":\"tet-error\",\"nodes\":[[0,0,0],[1,0,0],[0,1,0],[0,0,1]],\
  \"tetrahedra\":[[0,1,2,3]],\"a\":1,\"f\":0,\"u\":[5,5,5,5],\"flow\":[[0,0,0,0]],\
  \"fixed\":[\{\"faces\":[[0,1],[0,2],[0,3]],\"value\":5}],\
  \"exchange\":[\{\"face\":[0,0],\"value\":{h},\"outside\":{outside}}],\"tol\":{tol}}"

-- everything at the temperature of the air: nothing flows
#guard error (airCert "5" "\"1/1000\"") = ""
-- air at another temperature: with no flow the mismatch is `h (outside − u)²`, here 4
#guard error (airCert "7" "\"199/100\"" (h := "1")) ≠ ""
#guard error (airCert "7" "2" (h := "1")) = ""
-- a coefficient that is not above 0
#guard error (airCert "5" "1" (h := "0")) ≠ ""

/-! ### Elasticity (`elastic-tet-error`)

The same tetrahedron, with the stiffness 1 (the identity). The true displacement is `(x, 0, 0)`,
given on the three faces through the origin: the stress is 1 along `x`, and pulls with the force
`(1/2, 0, 0)` on face 0. -/

/-- The error of a refused certificate (empty if it passes). -/
def elasticError (s : String) : String := match verifyElasticTetJson s with
  | .ok _ => ""
  | .error e => e

/-- A certificate for the tetrahedron: node displacements, stress at each corner, and more. -/
def elasticCert (u1 : String := "[1,0,0]") (s : String := "[1,0,0,0,0,0]")
    (c11 : String := "1") (force : String := "[\"1/2\",0,0]") (parts : String := "xyz")
    (more : String := "") : String :=
  s!"\{\"kind\":\"elastic-tet-error\",\"nodes\":[[0,0,0],[1,0,0],[0,1,0],[0,0,1]],\
  \"tetrahedra\":[[0,1,2,3]],\"materials\":[[[{c11},0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],\
  [0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]],\"u\":[[0,0,0],{u1},[0,0,0],[0,0,0]],\
  \"stress\":[[{s},{s},{s},{s}]],\"fixed\":[\{\"faces\":[[0,1],[0,2],[0,3]],\
  \"parts\":\"{parts}\",\"slope\":[[1,0,0],[0,0,0],[0,0,0]]}],\
  \"forces\":[\{\"face\":[0,0],\"value\":{force}}],\"tol\":\"1/1000\"{more}}"

#guard elasticError elasticCert = ""
-- a wrong displacement, a stress that does not carry the force, a wrong force
#guard elasticError (elasticCert (u1 := "[2,0,0]")) ≠ ""
#guard elasticError (elasticCert (s := "[2,0,0,0,0,0]")) ≠ ""
#guard elasticError (elasticCert (force := "[\"1/3\",0,0]")) ≠ ""
-- a stress in balance that is far from `C ε`: the bound is too small
#guard elasticError (elasticCert (s := "[1,1,0,-1,0,0]") (force := "[\"1/2\",0,0]")) ≠ ""
#guard elasticError (elasticCert (s := "[2,0,0,0,0,-1]") (force := "[\"1/2\",\"-1/2\",0]")) ≠ ""
-- a stiffness that is not positive, a part with an unknown name, a face that is listed twice
#guard elasticError (elasticCert (c11 := "-1")) ≠ ""
#guard elasticError (elasticCert (parts := "xyw")) ≠ ""
#guard elasticError (elasticCert (more := ",\"free\":[[0,0]]")) ≠ ""
-- a stress `l = C α T` shifts the balance: the same strain, now without the force
#guard elasticError (elasticCert (force := "[0,0,0]")
  (more := ",\"prestress\":[[1,0,0,0,0,0]]")) = ""

/-! ### Heat over time (`tet-heat-error`)

The same tetrahedron, insulated on all sides, with `m = 2` and a heat source `f = 1`: its
temperature is `t / 2` everywhere. -/

/-- The error of a refused certificate over time (empty if it passes), goals included. -/
def heatError (s : String) : String :=
  let r : Except String Unit := do
    let c ← Englib.Run.fromJson? (α := TetHeatLit) (← Englib.Run.Json.parse s)
    let V ← verifyTetHeat c
    for g in c.goals.getD #[] do discard (verifyTetHeatGoal V "goal" g)
  match r with
  | .ok _ => ""
  | .error e => e

/-- The certificate, with the temperature at the times 0, 1 and 3. -/
def heatCert (u : String := "[[0,0,0,0],[0.5,0.5,0.5,0.5],[1.5,1.5,1.5,1.5]]")
    (times : String := "[0,1,3]") (initial : String := "0") (tol : String := "\"1/1000\"")
    (more : String := "") : String :=
  s!"\{\"kind\":\"tet-heat-error\",\"nodes\":[[0,0,0],[1,0,0],[0,1,0],[0,0,1]],\
  \"tetrahedra\":[[0,1,2,3]],\"m\":2,\"a\":1,\"f\":1,\"fixed\":[],\
  \"insulated\":[[0,0],[0,1],[0,2],[0,3]],\"initial\":{initial},\"times\":{times},\"u\":{u},\
  \"flow\":[[[0,0,0,0]],[[0,0,0,0]]],\"tol\":{tol}{more}}"

/-- A goal: the average between two of the times. -/
def average (first last : Nat) (lo hi : String) : String :=
  s!",\"goals\":[\{\"weight\":[6],\"first\":{first},\"last\":{last},\"lo\":{lo},\"hi\":{hi}}]"

#guard heatError heatCert = ""
-- too warm at the last time: the heat does not balance
#guard heatError (heatCert (u := "[[0,0,0,0],[0.5,0.5,0.5,0.5],[2,2,2,2]]")) ≠ ""
-- time must grow, from 0
#guard heatError (heatCert (times := "[0,1,1]")) ≠ ""
#guard heatError (heatCert (times := "[1,2,4]")) ≠ ""
-- the true start is 1 degree warmer: the error stays at m · volume = 1/3 (0.577² < 1/3 < 0.578²)
#guard heatError (heatCert (initial := "1") (tol := "\"577/1000\"")) ≠ ""
#guard heatError (heatCert (initial := "1") (tol := "\"578/1000\"")) = ""
-- the average (weight 1 / volume) goes from 1/2 to 3/2 between the times 1 and 3
#guard heatError (heatCert (more := average 1 2 "0.5" "1.5")) = ""
#guard heatError (heatCert (more := average 1 2 "0.5" "1.4")) ≠ ""
#guard heatError (heatCert (more := average 2 2 "1.5" "1.5")) = ""

/-! ### The faster fractions agree with Lean's -/

/-- Fractions with small, large and negative parts. -/
def samples : List Rat :=
  [0, 1, -1, 7 / 3, -5 / 6, 1 / 1000000007, 123456789012345678901234567890 / 7,
    -4611686018427387904 / 9, 3 / 4611686018427387903]

-- sums, differences and products, against cross multiplication in whole numbers
#guard samples.all fun x => samples.all fun y =>
  let d : Int := x.den * y.den
  (x + y).num * d == (x.num * y.den + y.num * x.den) * (x + y).den &&
    (x - y).num * d == (x.num * y.den - y.num * x.den) * (x - y).den &&
    (x * y).num * d == x.num * y.num * (x * y).den &&
    [x + y, x - y, x * y].all fun z => Nat.gcd z.num.natAbs z.den == 1
#guard samples.all fun x => samples.all fun y => y == 0 || x / y * y == x

end Englib.Tests.Tet
