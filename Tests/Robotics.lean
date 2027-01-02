/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public meta import Englib.Cert.Control.RobotClearance
public meta import Englib.Cert.Control.RobotInertia

/-!
# Tests: robots

An arm of length 1 turns by one radian, from the first axis; and the inertia of a link.
-/

namespace Englib.Tests.Robotics

open Englib.Cert

/-- Whether the arm passes a post at `at_`, with the piece in the parts `cuts`. -/
meta def arm (at_ cuts : String) (more : String := "") : Bool :=
  (verifyRobotClearanceJson s!"\{\"kind\":\"robot-clearance\",\"joints\":[\"shoulder\"],\
    \"frames\":[\{\"name\":\"arm\",\"moves\":[\{\"hinge\":\{\"axis\":\"z\",\"joint\":0}}]}],\
    \"bodies\":[\{\"name\":\"arm\",\"frame\":\"arm\",\"points\":[[0,0,0],[1,0,0]],\
    \"radius\":\"1/20\"},\{\"name\":\"post\",\"points\":[{at_}],\"radius\":\"1/10\"}],\
    \"pieces\":[\{\"joints\":[[0,1]],\"cuts\":[{cuts}]}],\"clearance\":\"1/10\"{more}}").isOk

/-- Two halves. -/
meta def halves : String := "{\"depth\":1},{\"depth\":1}"

-- Behind the arm, where it never comes.
#guard arm "[0,-1,0]" halves
-- In the middle of the way: clear at both ends, and refused.
#guard !arm "[\"7/10\",\"4/10\",0]" halves
-- At the start, and out of reach above.
#guard !arm "[1,0,0]" halves
#guard arm "[1,0,\"3/5\"]" halves
-- The parts must fill the piece.
#guard !arm "[0,-1,0]" "{\"depth\":1}"
-- A pair that may touch leaves nothing to check, which is refused.
#guard !arm "[0,-1,0]" halves ",\"mayTouch\":[[\"arm\",\"post\"]]"
-- The joint goes from 0 to 1.
#guard arm "[0,-1,0]" halves ",\"limits\":[[0,1]]"
#guard !arm "[0,-1,0]" halves ",\"limits\":[[0,\"9/10\"]]"

/-- Whether a link of mass 2 with its centre at the origin passes. -/
meta def link (inertia half : String) : Bool :=
  (verifyRobotInertiaJson s!"\{\"kind\":\"robot-inertia\",\"links\":[\{\"name\":\"a\",\
    \"mass\":2,\"centre\":[0,0,0],\"inertia\":\{{inertia}},\
    \"box\":\{\"low\":[{half.replace "+" "-"}],\"high\":[{half.replace "+" ""}]}}]}").isOk

/-- Two masses of 1 at `x = ±1`: on the edge of what is possible. -/
meta def dumbbell : String := "\"xx\":0,\"yy\":2,\"zz\":2,\"xy\":0,\"xz\":0,\"yz\":0"

#guard link dumbbell "+1,+1,+1"
-- The box is too short for them.
#guard !link dumbbell "\"+9/10\",+1,+1"
-- One moment is more than the sum of the other two.
#guard !link "\"xx\":5,\"yy\":2,\"zz\":2,\"xy\":0,\"xz\":0,\"yz\":0" "+9,+9,+9"
-- The moments fit, a product of inertia does not.
#guard link "\"xx\":2,\"yy\":2,\"zz\":2,\"xy\":1,\"xz\":0,\"yz\":0" "+9,+9,+9"
#guard !link "\"xx\":2,\"yy\":2,\"zz\":2,\"xy\":\"11/10\",\"xz\":0,\"yz\":0" "+9,+9,+9"

end Englib.Tests.Robotics
