/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: cascading outages of a power grid (`grid-cascade`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- An integer as a JSON rational. -/
def gcr (x : Int) : String := "{\"num\":" ++ toString x ++ ",\"den\":1}"

/-- A stage: the load bus's injection and angle (the slack's are `0`). -/
def gcStage (p θ : Int) : String :=
  "{\"injections\":[" ++ gcr 0 ++ "," ++ gcr p ++ "],\"angles\":[" ++ gcr 0 ++ "," ++ gcr θ ++
  "]}"

/-- Two parallel lines (susceptance 1, limit 2) from the slack to a load of 3; line 0 lost; the
slack's range up to `smax`, the load shed up to `shed`. -/
def twoLines (stages : List String) (smax shed : Int := 3) : String :=
  "{\"kind\":\"grid-cascade\",\"lines\":[{\"u\":0,\"v\":1,\"susceptance\":" ++ gcr 1 ++
  ",\"limit\":" ++ gcr 2 ++ "},{\"u\":0,\"v\":1,\"susceptance\":" ++ gcr 1 ++ ",\"limit\":" ++
  gcr 2 ++ "}],\"slack\":0,\"injections\":[" ++ gcr 0 ++ "," ++ gcr (-3) ++
  "],\"initial\":[0],\"slackMin\":" ++ gcr 0 ++ ",\"slackMax\":" ++ gcr smax ++
  ",\"maxShed\":" ++ gcr shed ++ ",\"stages\":[" ++ ",".intercalate stages ++ "]}"

/-- Whether a certificate is accepted. -/
def gcOk (s : String) : Bool := (Cert.verifyGridCascadeJson s).toBool

/- Accepted: line 1 carries 3 over its limit 2 and trips; the load is cut off and shed. -/
#guard gcOk (twoLines [gcStage (-3) (-3), gcStage 0 0])
/- Refused: the cascade has not stopped after the first stage. -/
#guard !gcOk (twoLines [gcStage (-3) (-3)])
/- Refused: 3 of load shed, above 2. -/
#guard !gcOk (twoLines [gcStage (-3) (-3), gcStage 0 0] 3 2)
/- Refused: the slack injects 3, above 2. -/
#guard !gcOk (twoLines [gcStage (-3) (-3), gcStage 0 0] 2 3)
/- Refused: the island still draws 1 with no line to feed it. -/
#guard !gcOk (twoLines [gcStage (-3) (-3), gcStage (-1) 0])
/- Refused: the load bus turned into a generator. -/
#guard !gcOk (twoLines [gcStage (-3) (-3), gcStage 1 0])
/- Refused: wrong angles in the first stage (flow 2, not 3). -/
#guard !gcOk (twoLines [gcStage (-3) (-2), gcStage 0 0])

/-- With a certificate, the cascade stops: in the last stage every line in service is within its
limit. -/
example (V : Cert.VerifiedGridCascade) : ∃ l ∈ V.stages.getLast?, ∀ j, l.out j = false →
    |l.S.flowOut l.out j| ≤ V.grid.limit j :=
  V.stable

end Englib.Tests
