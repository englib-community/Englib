/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: collapse loads of plane bodies (`plane-collapse`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: a unit square of strength 1 pressed from above, on a roller below and at its left, free
at its right. It collapses at a pressure of exactly `2 c = 2`: a stress of -2 along y carries it,
and squeezing it (`v = (x, -y)`) shows that nothing above is carried.
-/

open Englib Englib.Run Englib.Cert

namespace Englib.Tests.PlaneCollapse

/-- The square, with the claimed factors and the stress along y. -/
def cert (syy lo hi : String) : String :=
  let s := s!"[0,{syy},0]"
  let t := s!"[{s},{s},{s}]"
  s!"\{\"kind\":\"plane-collapse\",\"nodes\":[[0,0],[1,0],[1,1],[0,1]],\
  \"triangles\":[[0,1,2],[0,2,3]],\"strength\":1,\"rollers\":[[0,0],[1,2]],\
  \"loads\":[\{\"side\":[1,1],\"live\":[0,-1]}],\
  \"lower\":\{\"factor\":{lo},\"stress\":[{t},{t}]},\
  \"upper\":\{\"factor\":{hi},\
  \"velocity\":[[[0,0],[1,0],[1,-1]],[[0,0],[1,-1],[0,-1]]]}}"

/-- Whether the checker accepts a certificate. -/
def accepts (s : String) : Bool := (verifyPlaneCollapseJson s).toOption.isSome

#guard accepts (cert "-2" "2" "2")
#guard accepts (cert "-1" "1" "3")
-- A lower factor above the collapse load: the forces do not balance.
#guard !accepts (cert "-2" "\"21/10\"" "3")
-- A stress above the strength.
#guard !accepts (cert "\"-21/10\"" "\"21/10\"" "3")
-- An upper factor below the collapse load.
#guard !accepts (cert "-2" "2" "\"19/10\"")

end Englib.Tests.PlaneCollapse
