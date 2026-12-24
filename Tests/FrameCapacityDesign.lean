/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: capacity design of frames with demands proved from equilibrium
(`frame-capacity-design`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- An integer as a JSON rational. -/
def fcr (x : Int) : String := "{\"num\":" ++ toString x ++ ",\"den\":1}"

/-- A cantilever 2 long, fixed at node 0, with 10 down at its tip; a hinge at its base (strength
30, overstrength `over`); one protected part `part`. -/
def cantilever (part : String) (over : Int := 1) : String :=
  "{\"kind\":\"frame-capacity-design\",\"coords\":[[" ++ fcr 0 ++ "," ++ fcr 0 ++ "],[" ++
  fcr 2 ++ "," ++ fcr 0 ++ "]],\"members\":[{\"u\":0,\"v\":1}],\"supports\":[{\"node\":0," ++
  "\"restrained\":[true,true,true]}],\"loads\":[[" ++ fcr 0 ++ "," ++ fcr 0 ++ "," ++ fcr 0 ++
  "],[" ++ fcr 0 ++ "," ++ fcr (-10) ++ "," ++ fcr 0 ++ "]],\"overstrength\":" ++ fcr over ++
  ",\"fuses\":[{\"name\":\"base\",\"member\":0,\"end\":\"start\",\"strength\":" ++ fcr 30 ++
  "}],\"parts\":[" ++ part ++ "]}"

/-- The member's shear `fy`, said to be `other`, with strength `vs` and the free body of the
tip's vertical balance times `w`. -/
def shearPart (other vs w : Int) : String :=
  "{\"name\":\"shear\",\"demand\":[{\"member\":0,\"force\":\"fy\",\"factor\":" ++ fcr 1 ++
  "}],\"fuses\":[],\"other\":" ++ fcr other ++ ",\"strength\":" ++ fcr vs ++
  ",\"freeBody\":{\"nodes\":[{\"node\":1,\"weights\":[" ++ fcr 0 ++ "," ++ fcr w ++ "," ++
  fcr 0 ++ "]}]}}"

/-- The base moment, which is the hinge itself, with strength `ms`. -/
def hingePart (ms : Int) : String :=
  "{\"name\":\"base\",\"demand\":[{\"member\":0,\"force\":\"ms\",\"factor\":" ++ fcr 1 ++
  "}],\"fuses\":[{\"fuse\":\"base\",\"factor\":" ++ fcr 1 ++ "}],\"strength\":" ++ fcr ms ++
  ",\"freeBody\":{}}"

/-- Whether a certificate is accepted. -/
def fcdOk (s : String) : Bool := (Cert.verifyFrameCDJson s).toBool

/- Accepted: the tip's balance proves the shear is 10, within 12. -/
#guard fcdOk (cantilever (shearPart 10 12 (-1)))
/- Refused: 10 is above 9. -/
#guard !fcdOk (cantilever (shearPart 10 9 (-1)))
/- Refused: the free body with the wrong sign does not prove the shear. -/
#guard !fcdOk (cantilever (shearPart 10 12 1))
/- Refused: the shear is 10, not 8. -/
#guard !fcdOk (cantilever (shearPart 8 12 (-1)))
/- Accepted: the hinge moment, within 30 at an overstrength of 1. -/
#guard fcdOk (cantilever (hingePart 30))
/- Refused: at an overstrength of 2, the hinge can carry 60. -/
#guard !fcdOk (cantilever (hingePart 30) (over := 2))

/-! #### Span loads, sections and pinned members -/

/-- The cantilever with its tip load replaced by `5` per unit length down along it (`w = -5`:
the member runs to the right, so its left is up), and extra fields `more`. -/
def spanned (part : String) (more : String := "") : String :=
  (((cantilever part).replace ("[" ++ fcr 0 ++ "," ++ fcr (-10) ++ "," ++ fcr 0 ++ "]")
    ("[" ++ fcr 0 ++ "," ++ fcr 0 ++ "," ++ fcr 0 ++ "]")).dropEnd 1).toString ++
  ",\"spanLoads\":[{\"member\":0,\"w\":" ++ fcr (-5) ++ "}]" ++ more ++ "}"

/- The same total load spread along the member: the shear at the base is still 10. -/
#guard fcdOk (spanned (shearPart 10 12 (-1)))
#guard !fcdOk (spanned (shearPart 10 9 (-1)))
#guard !fcdOk (spanned (shearPart 8 12 (-1)))
/- Without the span load, nothing holds the tip: the shear is 0, not 10. -/
#guard !fcdOk ((((cantilever (shearPart 10 12 (-1))).replace
  ("[" ++ fcr 0 ++ "," ++ fcr (-10) ++ "," ++ fcr 0 ++ "]")
  ("[" ++ fcr 0 ++ "," ++ fcr 0 ++ "," ++ fcr 0 ++ "]"))))

/-- The shear at the section `at` (`num / den` of the length), said to be `other`, with the
tip's vertical balance as the free body. -/
def shearAt (num den other : Int) : String :=
  "{\"name\":\"shear\",\"demand\":[{\"member\":0,\"force\":\"fy\",\"at\":" ++
  "{\"num\":" ++ toString num ++ ",\"den\":" ++ toString den ++ "},\"factor\":" ++ fcr 1 ++
  "}],\"fuses\":[],\"other\":" ++ fcr other ++ ",\"strength\":" ++ fcr 12 ++
  ",\"freeBody\":{\"nodes\":[{\"node\":1,\"weights\":[" ++ fcr 0 ++ "," ++ fcr (-1) ++
  "," ++ fcr 0 ++ "]}]}}"

/- At the base the shear is 10, at midspan 5 (the load on the outer half), at the tip 0. -/
#guard fcdOk (spanned (shearAt 0 1 10))
#guard fcdOk (spanned (shearAt 1 2 5))
#guard fcdOk (spanned (shearAt 1 1 0))
#guard !fcdOk (spanned (shearAt 1 2 10))
/- Refused: a section outside the member. -/
#guard !fcdOk (spanned (shearAt 3 2 0))
/- Refused: a free body using the end moments of a member that is not pinned. -/
#guard !fcdOk (spanned ((shearPart 10 12 (-1)).replace "\"freeBody\":{"
  ("\"freeBody\":{\"pins\":[{\"member\":0,\"weights\":[" ++ fcr 1 ++ "," ++ fcr 0 ++
    "]}],")))

/-- With a certificate, every protected part holds in every loaded state in equilibrium whose
fuses are within their overstrength. -/
example (V : Cert.VerifiedFrameCD) {s : Frame.State V.n V.m} {lam : Fin V.L.nv → ℚ}
    (h : V.F.SpanEquilibrium V.sp s) (hL : Frame.Loaded V.L s lam)
    (hx : V.D.Within fun k => Frame.evalT s lam (V.fuseForm k)) :
    ∀ e ∈ V.D.parts.zip V.bodies, (∀ l ∈ e.1.lo, l ≤ Frame.evalT s lam e.2.2) ∧
      Frame.evalT s lam e.2.2 ≤ e.1.hi :=
  V.holds h hL hx

end Englib.Tests
