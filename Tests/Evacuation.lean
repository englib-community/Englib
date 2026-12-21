/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: evacuation of a building (`evacuation`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- An integer as a JSON rational. -/
def evr (x : Int) : String := "{\"num\":" ++ toString x ++ ",\"den\":1}"

/-- A room with 4 people, a corridor holding at most `hold`, the street; links room to corridor
and corridor to street, 2 people per step, the second taking `delay` steps; steps of 1 s,
`avail` s available; `flows` one row per step. -/
def roomCorridor (flows : List (Int × Int)) (hold : Int := 2) (delay : Nat := 1)
    (avail : Int := 3) (corridor : String := "C") : String :=
  "{\"kind\":\"evacuation\",\"spaces\":[{\"name\":\"R\",\"people\":" ++ evr 4 ++
  "},{\"name\":\"" ++ corridor ++ "\",\"people\":" ++ evr 0 ++ ",\"capacity\":" ++ evr hold ++
  "},{\"name\":\"X\",\"people\":" ++ evr 0 ++ ",\"exit\":true}],\"links\":[" ++
  "{\"from\":\"R\",\"to\":\"C\",\"capacity\":" ++ evr 2 ++ ",\"delay\":1}," ++
  "{\"from\":\"C\",\"to\":\"X\",\"capacity\":" ++ evr 2 ++ ",\"delay\":" ++ toString delay ++
  "}],\"step\":" ++ evr 1 ++ ",\"available\":" ++ evr avail ++ ",\"flows\":[" ++
  ",".intercalate (flows.map fun (a, b) => "[" ++ evr a ++ "," ++ evr b ++ "]") ++ "]}"

/-- Whether a certificate is accepted. -/
def evOk (s : String) : Bool := (Cert.verifyEvacuationJson s).toBool

/-- The schedule: 2 into the corridor, then 2 more while 2 go out, then the last 2 go out. -/
def evPlan : List (Int × Int) := [(2, 0), (2, 2), (0, 2)]

/- Accepted: everyone is in the street after 3 steps of 1 s, within 3 s. -/
#guard evOk (roomCorridor evPlan)
/- Refused: 3 s needed, 2 available. -/
#guard !evOk (roomCorridor evPlan (avail := 2))
/- Refused: the corridor would hold 2, above 1. -/
#guard !evOk (roomCorridor evPlan (hold := 1))
/- Refused: one person leaves the empty corridor at the first step. -/
#guard !evOk (roomCorridor [(2, 1), (2, 1), (0, 2)])
/- Refused: 3 people through a door that lets 2 in per step. -/
#guard !evOk (roomCorridor [(3, 0), (1, 2), (0, 2)] (hold := 3))
/- Refused: a negative flow. -/
#guard !evOk (roomCorridor [(2, 0), (2, 2), (0, 2), (0, -1)] (avail := 4))
/- Refused: two people still in the corridor after the last step. -/
#guard !evOk (roomCorridor [(2, 0), (2, 2)])
/- Refused: the last two are still on the stair (2 steps long) after the last step. -/
#guard !evOk (roomCorridor evPlan (delay := 2))
/- Accepted: with the 2-step stair, one more step. -/
#guard evOk (roomCorridor (evPlan ++ [(0, 0)]) (delay := 2) (avail := 4))
/- Refused: a link to a space that does not exist. -/
#guard !evOk (roomCorridor evPlan (corridor := "D"))

/-- With a certificate, the places of safety hold everyone who was inside at the start. -/
example (V : Cert.VerifiedEvacuation) :
    ∑ i, (if V.B.exit i then V.B.occ V.f V.T i else 0) = ∑ i, V.B.init i :=
  V.evacuated

end Englib.Tests
