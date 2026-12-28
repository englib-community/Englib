/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: forces in a mechanism

A slider-crank solved by hand: a crank of 50 mm at 100 rad/s, a rod of 200 mm, one moving mass, the
piston of 2 kg. Its acceleration is `ω² r (1 + r/l) = 625 m/s²` at 0° and `375 m/s²` at 180°, so the
largest force in the crank pin is 1250 N.
-/

open Englib Englib.Cert

namespace Englib.Tests.Kinetostatics

/-- Why a certificate is refused; empty when it is accepted. -/
def refusal {α : Type} : Except String α → String
  | .ok _ => ""
  | .error e => e

/-- Whether a text contains another. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The slider-crank, with the rest of the piston, the loads and the limits. -/
def sliderCrank (piston loads limits : String) (speed : String := "[100,100]") : String :=
  "{\"kind\":\"linkage-forces\",\"points\":[{\"name\":\"O\",\"fixed\":[0,0]}," ++
    "{\"name\":\"A\",\"around\":\"O\",\"at\":[0.05,0]},{\"name\":\"B\",\"start\":[0.25,0]}]," ++
    "\"links\":[{\"from\":\"A\",\"to\":\"B\",\"length\":0.2}],\"guides\":[{\"point\":\"B\"," ++
    "\"through\":[0,0],\"direction\":[1,0]}],\"turn\":{\"from\":0,\"to\":360}," ++
    "\"startWithin\":0.001,\"speed\":" ++ speed ++ ",\"unit\":\"rad/s\",\"bodies\":[" ++
    "{\"name\":\"crank\",\"points\":[\"O\",\"A\"]},{\"name\":\"rod\",\"points\":[\"A\",\"B\"]}," ++
    "{\"name\":\"piston\",\"slides\":\"B\"" ++ piston ++ "}],\"loads\":[" ++ loads ++
    "],\"forceLimits\":[" ++ limits ++ "]}"

/-- The answer. -/
def bears (piston loads limits : String) (speed : String := "[100,100]") : String :=
  refusal (verifyLinkageForcesJson (sliderCrank piston loads limits speed))

/-- A limit on the force in the crank pin. -/
def pin (hi : String) : String :=
  "{\"name\":\"pin\",\"type\":\"pin-force\",\"body\":\"rod\",\"point\":\"A\",\"max\":" ++ hi ++ "}"

/-- A limit on the acceleration of the piston. -/
def acceleration (hi : String) : String :=
  "{\"name\":\"a\",\"type\":\"acceleration\",\"point\":\"B\",\"max\":" ++ hi ++ "}"

#guard bears ",\"mass\":2" "" (pin "1251") == ""
#guard has (bears ",\"mass\":2" "" (pin "1249")) "broken"
#guard bears "" "" (acceleration "626") == ""
#guard has (bears "" "" (acceleration "624")) "broken"
-- A constant push of 1000 N on a piston without mass: the torque does no work over a turn.
#guard has (bears "" "{\"body\":\"piston\",\"force\":[-1000,0]}"
  "{\"name\":\"T\",\"type\":\"torque\",\"min\":1}") "broken"
-- Values that mean nothing.
#guard has (bears ",\"mass\":0" "" (pin "1251")) "mass"
#guard has (bears ",\"mass\":2" "" "") "at least one limit"
#guard has (bears ",\"mass\":2" "" (pin "1251") "[0,100]") "speed"
#guard has (bears ",\"mass\":2" "" (pin "1251") "[-100,-100]") "speed"

/-- What an accepted certificate says: at every time there is exactly one set of forces that obeys
the equations of Newton and Euler, and it keeps every limit. -/
example (W : VerifiedLinkageForces) :=
  W.forces

end Englib.Tests.Kinetostatics
