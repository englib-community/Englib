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

/-- With a certificate without `states`, every protected part holds whatever the fuses carry
up to their overstrength. -/
example (V : Cert.VerifiedCapacityDesign) (hs : V.states = none) (hc : V.cons = #[])
    {x : Fin V.f → ℚ} (hx : V.D.Within x) : ∀ P ∈ V.D.parts, P.Holds x :=
  V.within_parts hs hc hx

/-! #### States: the parts checked at given fuse forces only -/

/-- The two hinges with a shear strength `vs` and extra fields. -/
def withExtra (vs : Int) (more : String) : String :=
  ((twoHinges vs).dropEnd 1).toString ++ more ++ "}"

/-- One state with the forces of the hinges `a` and `b`. -/
def oneState (a b : Int) : String :=
  ",\"states\":[{\"name\":\"mechanism\",\"forces\":{\"a\":" ++ cdr a ++ ",\"b\":" ++ cdr b ++
  "}}]"

/- A shear strength of 5 is refused over every combination (the hinges deliver 10) ... -/
#guard !cdOk (twoHinges 5)
/- ... but holds at the state where the hinges carry 4 each. -/
#guard cdOk (withExtra 5 (oneState 4 4))
/- Refused: a state where they carry 10 each, and a state beyond a hinge's strength. -/
#guard !cdOk (withExtra 5 (oneState 10 10))
#guard !cdOk (withExtra 20 (oneState 11 0))
/- Refused: a state with a fuse that does not exist. -/
#guard !cdOk (withExtra 5 ",\"states\":[{\"name\":\"s\",\"forces\":{\"c\":0}}]")

/-! #### Amplified groups

Hinge `a` has a ratio `10 / 4`, hinge `b` `10 / 5`, so `Ω = 2`; with `k = 11/10` the
amplification is `2.2`, and the shear `1 + 2.2 · load` must stay within 10. -/

/-- A group with the factor `k = 11/10`, the given extra fields and the shear's `load`. -/
def group (load : Int) (more : String := "") (fa : Int := 4) (fb : Int := 5) : String :=
  ",\"amplified\":[{\"name\":\"g\",\"factor\":{\"num\":11,\"den\":10}" ++ more ++
  ",\"fuses\":[{\"fuse\":\"a\",\"force\":" ++ cdr fa ++ "},{\"fuse\":\"b\",\"force\":" ++
  cdr fb ++ "}],\"parts\":[{\"part\":\"shear\",\"base\":" ++ cdr 1 ++ ",\"load\":" ++
  cdr load ++ "}]}]"

#guard cdOk (withExtra 10 (group 4))
/- `1 + 2.2 · 5 = 12 > 10`: refused. -/
#guard !cdOk (withExtra 10 (group 5))
/- With the amplification capped at `3/2`: `1 + 1.5 · 5 = 8.5`. -/
#guard cdOk (withExtra 10 (group 5 ",\"cap\":{\"num\":3,\"den\":2}"))
/- With `Ω` at least 3: `1 + 3.3 · 3 = 10.9 > 10`. -/
#guard !cdOk (withExtra 10 (group 3 ",\"omegaMin\":{\"num\":3,\"den\":1}"))
/- Strength 20, overstrength 2: without the overstrength in the resistance, `Ω = 2` and
`1 + 2.2 · 5 = 12` holds; with it, `Ω = 4` and `1 + 4.4 · 5 = 23` does not. -/
#guard cdOk (((twoHinges 20 (over := 2)).dropEnd 1).toString ++ group 5 ++ "}")
#guard !cdOk (((twoHinges 20 (over := 2)).dropEnd 1).toString ++
  group 5 ",\"overstrength\":true" ++ "}")
/- No fuse with a design force above 0: `Ω` is not defined, refused. -/
#guard !cdOk (withExtra 10 (group 1 (fa := 0) (fb := 0)))


/-! #### Constraints: the parts checked over the fuse forces that satisfy linear constraints -/

/-- One half, as a JSON rational. -/
def cdHalf : String := "{\"num\":1,\"den\":2}"

/-- Two hinges of strength 10 and a shear part with demand `(a + b) / 2` and strength `vs`,
with the part's extra fields `mults` and the certificate's extra fields `more`. -/
def consCert (vs : Int) (mults more : String) : String :=
  "{\"kind\":\"capacity-design\",\"overstrength\":" ++ cdr 1 ++ ",\"fuses\":[" ++
  "{\"name\":\"a\",\"strength\":" ++ cdr 10 ++ "},{\"name\":\"b\",\"strength\":" ++
  cdr 10 ++ "}],\"parts\":[{\"name\":\"shear\",\"demand\":[{\"fuse\":\"a\",\"factor\":" ++
  cdHalf ++ "},{\"fuse\":\"b\",\"factor\":" ++ cdHalf ++ "}],\"strength\":" ++ cdr vs ++
  mults ++ "}]" ++ more ++ "}"

/-- The storey: `lo ≤ a + b ≤ hi` (a limit left out when `none`). -/
def storey (lo hi : Option Int) : String :=
  ",\"constraints\":[{\"name\":\"storey\",\"terms\":[{\"fuse\":\"a\",\"factor\":" ++
  cdr 1 ++ "},{\"fuse\":\"b\",\"factor\":" ++ cdr 1 ++ "}]" ++
  (match lo with | some l => ",\"lower\":" ++ cdr l | none => "") ++
  (match hi with | some h => ",\"upper\":" ++ cdr h | none => "") ++ "}]"

/-- The multipliers `up` and `down` (JSON rationals) of the constraint `name`. -/
def cdMults (up down : String) (name : String := "storey") : String :=
  ",\"multipliers\":{\"upper\":[{\"constraint\":\"" ++ name ++ "\",\"multiplier\":" ++ up ++
  "}],\"lower\":[{\"constraint\":\"" ++ name ++ "\",\"multiplier\":" ++ down ++ "}]}"

/- Accepted: with `a + b = 12`, the shear is exactly 6, proved by the multipliers 1/2. -/
#guard cdOk (consCert 6 (cdMults cdHalf cdHalf) (storey (some 12) (some 12)))
/- Refused: a strength of 5 is below 6. -/
#guard !cdOk (consCert 5 (cdMults cdHalf cdHalf) (storey (some 12) (some 12)))
/- Refused: without multipliers, only the fuses' ranges bound the shear (10). -/
#guard !cdOk (consCert 6 "" (storey (some 12) (some 12)))
/- Refused: poor multipliers (1 instead of 1/2) give a bound of 22. -/
#guard !cdOk (consCert 6 (cdMults (cdr 1) cdHalf) (storey (some 12) (some 12)))
/- Refused: a positive multiplier of the lower side needs the constraint's lower limit. -/
#guard !cdOk (consCert 6 (cdMults cdHalf cdHalf) (storey none (some 12)))
/- Accepted: `a + b ≤ 12` alone bounds the shear from above; from below, the ranges give -10,
within a strength of 10. -/
#guard cdOk (consCert 10 (",\"multipliers\":{\"upper\":[{\"constraint\":\"storey\"," ++
  "\"multiplier\":" ++ cdHalf ++ "}]}") (storey none (some 12)))
/- Refused: a multiplier of a constraint that does not exist. -/
#guard !cdOk (consCert 6 (cdMults cdHalf cdHalf "roof") (storey (some 12) (some 12)))
/- Refused: multipliers without constraints. -/
#guard !cdOk (consCert 10 (cdMults cdHalf cdHalf) "")
/- Refused: states and constraints together. -/
#guard !cdOk (consCert 6 (cdMults cdHalf cdHalf) (storey (some 12) (some 12) ++ oneState 6 6))

/-- The storey in columns: no `demand`, `terms` or `multipliers`, but `demandMatrix`,
`constraintMatrix` and `multiplierMatrix` (with the strength `vs` and multiplier `y`). -/
def consColumns (vs : Int) (y : String) (more : String := "") : String :=
  "{\"kind\":\"capacity-design\",\"overstrength\":" ++ cdr 1 ++ ",\"fuses\":[" ++
  "{\"name\":\"a\",\"strength\":" ++ cdr 10 ++ "},{\"name\":\"b\",\"strength\":" ++
  cdr 10 ++ "}],\"parts\":[{\"name\":\"shear\",\"strength\":" ++ cdr vs ++ "}]," ++
  "\"constraints\":[{\"name\":\"storey\",\"lower\":" ++ cdr 12 ++ ",\"upper\":" ++
  cdr 12 ++ "}],\"demandMatrix\":[[" ++ cdHalf ++ "," ++ cdHalf ++ "]]," ++
  "\"constraintMatrix\":[[1,1]],\"multiplierMatrix\":{\"upper\":[[" ++ y ++
  "]],\"lower\":[[" ++ y ++ "]]}" ++ more ++ "}"

/- Accepted: the columns give the same certificate as the accepted storey above. -/
#guard cdOk (consColumns 6 cdHalf)
/- Refused: the same columns with a strength of 5. -/
#guard !cdOk (consColumns 5 cdHalf)
/- Refused: a row of the demand matrix of the wrong length. -/
#guard !cdOk ((consColumns 6 cdHalf).replace "\"demandMatrix\":[[" "\"demandMatrix\":[[0,")
/- Refused: a demand given twice, in `demand` and in `demandMatrix`. -/
#guard !cdOk ((consColumns 6 cdHalf).replace "\"name\":\"shear\","
  "\"name\":\"shear\",\"demand\":[],")

/-- The message of a refusal of `s` (empty if it passes). -/
def cdWhy (s : String) : String :=
  match Cert.verifyCapacityDesignJson s with | .ok _ => "" | .error e => e

/- Not proved with these multipliers (`0`, the box bound): the refusal says so, and the
command-line checker reports `"outcome": "not-proved"`. -/
#guard Cert.refusalOutcome (cdWhy (consColumns 6 "0")) == "not-proved"
#guard Cert.refusalOutcome (cdWhy (consCert 6 "" (storey (some 12) (some 12)))) == "not-proved"
/- A malformed certificate is refused otherwise. -/
#guard Cert.refusalOutcome (cdWhy (consCert 6 (cdMults cdHalf cdHalf "roof")
  (storey (some 12) (some 12)))) == "refused"

/-- With a certificate without `states`, every protected part holds over the fuse forces within
the overstrength that satisfy the constraints. -/
example (V : Cert.VerifiedCapacityDesign) (hs : V.states = none) {x : Fin V.f → ℚ}
    (hx : V.D.Within x) (hc : ∀ C ∈ V.cons.toList, C.Holds x) :
    ∀ P ∈ V.D.parts, P.Holds x :=
  V.constrained_parts hs hx hc

end Englib.Tests
