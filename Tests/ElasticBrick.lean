/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: 3D elasticity certificates (`elastic-brick-error`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: two unit cubes side by side along `x`, `C` with `λ = μ = 1` (3 and 1 on the diagonal
of the first three rows, 1 off it; 1 on the last three), pulled along `x` by a traction of 1 on
the right face, on rollers on the faces `x = 0`, `y = 0` and `z = 0`. The exact stress is
`σ_xx = 1`, the exact displacement `(2x/5, −y/10, −z/10)`, so any bound above 0 is proved.
-/

open Englib.Cert

namespace Englib.Tests.ElasticBrick

/-- Whether an `elastic-brick-error` certificate passes. -/
def passes (s : String) : Bool := (verifyElasticBrickJson s).toOption.isSome

/-- The error of a refused certificate (empty if it passes). -/
def error (s : String) : String := match verifyElasticBrickJson s with
  | .ok _ => ""
  | .error e => e

/-- The fraction `a / b` in JSON. -/
def q (a : Int) (b : Nat := 1) : String := s!"\{\"num\":{a},\"den\":{b}}"

/-- A row of the stiffness. -/
def row (l : List Int) : String := "[" ++ ",".intercalate (l.map (q ·)) ++ "]"

/-- The stiffness with `λ = μ = 1`, its entry `(0, 0)` replaced by `c00`. -/
def stiff (c00 : Int := 3) : String :=
  "[" ++ ",".intercalate [row [c00, 1, 1, 0, 0, 0], row [1, 3, 1, 0, 0, 0],
    row [1, 1, 3, 0, 0, 0], row [0, 0, 0, 1, 0, 0], row [0, 0, 0, 0, 1, 0],
    row [0, 0, 0, 0, 0, 1]] ++ "]"

/-- `2x/5`. -/
def ux : String := s!"[[[{q 0}]],[[{q 2 5}]]]"

/-- `−y/10`. -/
def uy : String := s!"[[[{q 0}],[{q (-1) 10}]]]"

/-- `−z/10`. -/
def uz : String := s!"[[[{q 0},{q (-1) 10}]]]"

/-- The constant polynomial `a / b`. -/
def c (a : Int) (b : Nat := 1) : String := s!"[[[{q a b}]]]"

/-- The faces on the boundary, with the traction `tx` on the right one. -/
def faces (tx : String) : String :=
  s!"[\{\"brick\":0,\"face\":\"xMin\",\"fix\":\"x\"},\
  \{\"brick\":1,\"face\":\"xMax\",\"t\":[{tx},[],[]]},\
  \{\"brick\":0,\"face\":\"yMin\",\"fix\":\"y\"},\{\"brick\":1,\"face\":\"yMin\",\"fix\":\"y\"},\
  \{\"brick\":0,\"face\":\"zMin\",\"fix\":\"z\"},\{\"brick\":1,\"face\":\"zMin\",\"fix\":\"z\"},\
  \{\"brick\":0,\"face\":\"yMax\"},\{\"brick\":1,\"face\":\"yMax\"},\
  \{\"brick\":0,\"face\":\"zMax\"},\{\"brick\":1,\"face\":\"zMax\"}]"

/-- A certificate for the two cubes with the displacement `u` (along `x`) and the stress `sxx`
(the same in both bricks), the traction `tx` on the right face and the stiffness `C`. -/
def cert (u sxx tx : String) (tol : String := q 1 1000) (C : String := stiff)
    (fs : String := faces tx) : String :=
  s!"\{\"kind\":\"elastic-brick-error\",\"x\":[{q 0},{q 1},{q 2}],\"y\":[{q 0},{q 1}],\
  \"z\":[{q 0},{q 1}],\"bricks\":[[0,0,0],[1,0,0]],\"C\":{C},\
  \"u\":[[{u},{uy},{uz}],[{u},{uy},{uz}]],\
  \"s\":[[{sxx},[],[],[],[],[]],[{sxx},[],[],[],[],[]]],\"faces\":{fs},\"tol\":{tol}}"

/-- `x / 2`, a displacement that is not the exact one. -/
def half : String := s!"[[[{q 0}]],[[{q 1 2}]]]"

#guard passes (cert ux (c 1) (c 1))
-- Too much tension: the traction on the right face differs from the load.
#guard (error (cert ux (c 1) (c 2))).startsWith "brick 1, face xMax: on this face"
-- A displacement that is not the exact one: the error is above 0.
#guard (error (cert half (c 1) (c 1))).startsWith "the error may exceed tol"
-- ... but a bound above it is proved.
#guard passes (cert half (c 1) (c 1) (q 1))
-- A stress that does not balance: `σ_xx = x` with no load.
#guard (error (cert ux s!"[[[{q 0}]],[[{q 1}]]]" (c 1))).startsWith
  "brick 0: the stress does not balance"
-- A face on the boundary left out of `faces`.
#guard (error ((cert ux (c 1) (c 1)).replace ",{\"brick\":1,\"face\":\"zMax\"}" "")).startsWith
  "brick 1, face zMax: no other brick"
-- A shared face listed in `faces`.
#guard (error (cert ux (c 1) (c 1) (fs := (faces (c 1)).replace "\"zMax\"}]"
  "\"zMax\"},{\"brick\":0,\"face\":\"xMax\"}]"))).startsWith
  "faces[10]: face xMax of brick 0 is shared"
-- A stiffness that is not positive definite.
#guard (error (cert ux (c 1) (c 1) (C := stiff 0))).startsWith "C (brick 0): the stiffness"
-- A stiffness that is not symmetric.
#guard (error (cert ux (c 1) (c 1)
  (C := (stiff).replace "[{\"num\":3,\"den\":1},{\"num\":1,\"den\":1}" "[{\"num\":3,\"den\":1},\
  {\"num\":2,\"den\":1}"))).startsWith "C: the stiffness must be symmetric"
-- A brick listed twice.
#guard (error ((cert ux (c 1) (c 1)).replace "[[0,0,0],[1,0,0]]" "[[0,0,0],[0,0,0]]")).startsWith
  "bricks[1]: the brick"

end Englib.Tests.ElasticBrick
