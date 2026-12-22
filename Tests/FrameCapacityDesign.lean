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

/-- With a certificate, every protected part holds in every loaded state in equilibrium whose
fuses are within their overstrength. -/
example (V : Cert.VerifiedFrameCD) {s : Frame.State V.n V.m} {lam : Fin V.L.nv → ℚ}
    (h : V.F.Equilibrium s) (hL : Frame.Loaded V.L s lam)
    (hx : V.D.Within fun k => Frame.val s lam (V.fuseVar k)) :
    ∀ e ∈ V.D.parts.zip V.bodies, (∀ l ∈ e.1.lo, l ≤ Frame.evalT s lam e.2.2) ∧
      Frame.evalT s lam e.2.2 ≤ e.1.hi :=
  V.holds h hL hx

end Englib.Tests
