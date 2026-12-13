/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Space frames

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Space frames -/

/-- A cantilever 2 long along x, fixed at node 0, with a downward load 1 at its tip: the force
on the member at its start is 1 up, the moment there −2 about y, nothing at the tip. -/
def spaceCantilever (bound2 : String) : String :=
  "{\"kind\":\"space-frame\",\"coords\":[[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1}],[{\"num\":2,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}]]," ++
  "\"loads\":[[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1},{\"num\":-1,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1}]],\"reactions\":[[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":1,\"den\":1},{\"num\":0,\"den\":1},{\"num\":-2,\"den\":1},{\"num\":0,\"den\":1}]," ++
  "[{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}," ++
  "{\"num\":0,\"den\":1},{\"num\":0,\"den\":1}]],\"supports\":[{\"node\":0,\"restrained\":" ++
  "[true,true,true,true,true,true]}],\"members\":[{\"u\":0,\"v\":1,\"orient\":" ++
  "[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],\"f\":[{\"num\":0," ++
  "\"den\":1},{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}],\"ms\":[{\"num\":0,\"den\":1}," ++
  "{\"num\":-2,\"den\":1},{\"num\":0,\"den\":1}],\"me\":[{\"num\":0,\"den\":1},{\"num\":0," ++
  "\"den\":1},{\"num\":0,\"den\":1}],\"axial\":{\"num\":100,\"den\":1},\"shear2\":{\"num\":10," ++
  "\"den\":1},\"shear3\":{\"num\":10,\"den\":1},\"torsion\":{\"num\":10,\"den\":1}," ++
  "\"bending2\":{\"num\":10,\"den\":1},\"bending3\":{\"num\":10,\"den\":1},\"boundN\":" ++
  "{\"num\":0,\"den\":1},\"bound2\":" ++ bound2 ++ ",\"bound3\":{\"num\":0,\"den\":1}}]}"

#guard match Englib.Cert.verifySpaceFrameJson (spaceCantilever "{\"num\":2,\"den\":1}") with
  | .ok V => V.n == 2 && V.m == 1
  | .error _ => false

/- The bending moment at the fixed end is 2: a bound of 1 is refused, and the message says
which moment and what bound would do. -/
#guard match Englib.Cert.verifySpaceFrameJson (spaceCantilever "{\"num\":1,\"den\":1}") with
  | .ok _ => false
  | .error e => (e.splitOn "bending moment about e2 at its start").length == 2 &&
      (e.splitOn "bound2 of at least 2").length == 2
