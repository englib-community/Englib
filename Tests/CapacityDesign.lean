/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: capacity design (`capacity-design`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- An integer as a JSON rational. -/
def cdr (x : Int) : String := "{\"num\":" ++ toString x ++ ",\"den\":1}"

/-- Two hinges of strength 10 (overstrength `over`); a shear part with demand `(a + b) / 2 +
other` and strength `vs`; the second hinge listed under the name `second`. -/
def twoHinges (vs : Int) (over : Int := 1) (other : Int := 0) (second : String := "b")
    (hinge : Int := 10) : String :=
  "{\"kind\":\"capacity-design\",\"overstrength\":" ++ cdr over ++ ",\"fuses\":[" ++
  "{\"name\":\"a\",\"strength\":" ++ cdr hinge ++ "},{\"name\":\"b\",\"strength\":" ++
  cdr 10 ++ "}],\"parts\":[{\"name\":\"shear\",\"demand\":[{\"fuse\":\"a\",\"factor\":" ++
  "{\"num\":1,\"den\":2}},{\"fuse\":\"" ++ second ++ "\",\"factor\":{\"num\":1,\"den\":2}}]," ++
  "\"other\":" ++ cdr other ++ ",\"strength\":" ++ cdr vs ++ "}]}"

/-- Whether a certificate is accepted. -/
def cdOk (s : String) : Bool := (Cert.verifyCapacityDesignJson s).toBool

/- Accepted: the hinges deliver at most 10 of shear, the strength is 10. -/
#guard cdOk (twoHinges 10)
/- Refused: with an overstrength of 2, they deliver 20. -/
#guard !cdOk (twoHinges 10 (over := 2))
/- Accepted: 20 of strength with an overstrength of 2. -/
#guard cdOk (twoHinges 20 (over := 2))
/- Refused: 3 more from gravity. -/
#guard !cdOk (twoHinges 10 (other := 3))
/- Refused: gravity the other way pushes the demand to -13, beyond -10. -/
#guard !cdOk (twoHinges 10 (other := -3))
/- Refused: an overstrength below 1. -/
#guard !cdOk (twoHinges 10 (over := 0))
/- Refused: a fuse with a negative strength. -/
#guard !cdOk (twoHinges 10 (hinge := -1))
/- Refused: a demand on a fuse that does not exist. -/
#guard !cdOk (twoHinges 10 (second := "c"))

/-- One fuse `a` of strength 10; a one-sided part with demand `-a + other`, at most 5 (or both
ways with strength 5 when `one` is false); the terms `terms` (JSON) instead when given. -/
def oneSided (other : Int) (one : Bool := true) (terms : String := "") : String :=
  "{\"kind\":\"capacity-design\",\"overstrength\":" ++ cdr 1 ++ ",\"fuses\":[" ++
  "{\"name\":\"a\",\"strength\":" ++ cdr 10 ++ "},{\"name\":\"b\",\"strength\":" ++ cdr 10 ++
  "}],\"parts\":[{\"name\":\"side\",\"demand\":" ++
  (if terms.isEmpty then "[{\"fuse\":\"a\",\"factor\":" ++ cdr (-1) ++ "}]" else terms) ++
  ",\"other\":" ++ cdr other ++ ",\"strength\":" ++ cdr 5 ++
  (if one then ",\"oneSided\":true" else "") ++ "}]}"

/- Accepted: the demand runs from -30 to -10, below 5; no limit the other way. -/
#guard cdOk (oneSided (-20))
/- Refused: the same part limited both ways (-30 is beyond -5). -/
#guard !cdOk (oneSided (-20) (one := false))
/- Refused: one side, but the demand reaches 6. -/
#guard !cdOk (oneSided (-4))
/- Refused: a fuse listed twice. -/
#guard !cdOk (oneSided (-20) (terms := "[{\"fuse\":\"a\",\"factor\":" ++ cdr (-1) ++
  "},{\"fuse\":\"a\",\"factor\":" ++ cdr 0 ++ "}]"))
/- Refused: the fuses out of order. -/
#guard !cdOk (oneSided (-20) (terms := "[{\"fuse\":\"b\",\"factor\":" ++ cdr 0 ++
  "},{\"fuse\":\"a\",\"factor\":" ++ cdr (-1) ++ "}]"))
/- Accepted: the same fuses in order. -/
#guard cdOk (oneSided (-20) (terms := "[{\"fuse\":\"a\",\"factor\":" ++ cdr (-1) ++
  "},{\"fuse\":\"b\",\"factor\":" ++ cdr 0 ++ "}]"))

/-- With a certificate, every protected part holds whatever the fuses carry up to their
overstrength. -/
example (V : Cert.VerifiedCapacityDesign) {x : Fin V.f → ℚ} (hx : V.D.Within x) :
    ∀ P ∈ V.D.parts, P.Holds x :=
  V.within_parts hx

end Englib.Tests
