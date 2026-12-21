/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: plane elasticity certificates (`elastic-tri-error`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: a unit square of two triangles, `C = [[2, 1, 0], [1, 2, 0], [0, 0, 1]]`, pulled along
`x` by a tension of 1 on its right side, on rollers on its left and bottom sides. The exact
stress is `σ_xx = 1`, the exact displacement `(2x/3, −y/3)`, so any bound above 0 is proved
(the checker refuses `tol = 0`).
-/

open Englib.Cert

namespace Englib.Tests.ElasticTri

/-- Whether an `elastic-tri-error` certificate passes. -/
def passes (s : String) : Bool := (verifyElasticTriJson s).toOption.isSome

/-- The error of a refused certificate (empty if it passes). -/
def error (s : String) : String := match verifyElasticTriJson s with
  | .ok _ => ""
  | .error e => e

/-- The fraction `a / b` in JSON. -/
def q (a : Int) (b : Nat := 1) : String := s!"\{\"num\":{a},\"den\":{b}}"

/-- A certificate for the square with the displacement `ux`, `uy`, the stress `sxx` (the same on
both triangles, as JSON polynomials) and the pressure on the right side. -/
def cert (ux uy sxx pr : String) (tol : String := q 1 1000) : String :=
  s!"\{\"kind\":\"elastic-tri-error\",\"nodes\":[[{q 0},{q 0}],[{q 1},{q 0}],[{q 1},{q 1}],\
  [{q 0},{q 1}]],\"triangles\":[[0,1,2],[0,2,3]],\"C\":[[{q 2},{q 1},{q 0}],\
  [{q 1},{q 2},{q 0}],[{q 0},{q 0},{q 1}]],\
  \"ux\":[{ux},{ux}],\"uy\":[{uy},{uy}],\"sxx\":[{sxx},{sxx}],\"syy\":[[],[]],\"sxy\":[[],[]],\
  \"edges\":[\{\"side\":[0,0],\"fix\":\"y\"},\{\"side\":[0,1],\"pressure\":{pr}},\
  \{\"side\":[1,1]},\{\"side\":[1,2],\"fix\":\"x\"}],\"tol\":{tol}}"

/-- `2x/3`. -/
def ux : String := s!"[[{q 0}],[{q 2 3}]]"

/-- `−y/3`. -/
def uy : String := s!"[[{q 0},{q (-1) 3}]]"

/-- The constant polynomial `a / b`. -/
def c (a : Int) (b : Nat := 1) : String := s!"[[{q a b}]]"

/-- `x / 2`, a displacement that is not the exact one. -/
def half : String := s!"[[{q 0}],[{q 1 2}]]"

#guard passes (cert ux uy (c 1) (c (-1)))
-- Too little tension: the traction on the right side differs from the load.
#guard (error (cert ux uy (c 1) (c (-2)))).startsWith "triangle 0, side 1: on this side"
-- A displacement that is not the exact one: the error is above 0.
#guard (error (cert half uy (c 1) (c (-1)))).startsWith "the error may exceed tol"
-- ... but a bound above it is proved.
#guard passes (cert half uy (c 1) (c (-1)) (q 1))
-- A stress that does not balance: `σ_xx = x` with no load.
#guard (error (cert ux uy s!"[[{q 0}],[{q 1}]]" (c (-1)))).startsWith
  "triangle 0: the stress does not"
-- A side on the edge left out of `edges`.
#guard (error ((cert ux uy (c 1) (c (-1))).replace ",{\"side\":[1,1]}" "")).startsWith
  "triangle 1, side 1: no other triangle"

end Englib.Tests.ElasticTri
