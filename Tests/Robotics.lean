/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public meta import Englib.Cert.Control.RobotClearance
public meta import Englib.Cert.Control.RobotInertia
public meta import Englib.Cert.Control.RobotPose
public meta import Englib.Cert.Control.RobotSeparation
public meta import Englib.Cert.Control.RobotSpeed
public meta import Englib.Cert.Control.RobotTorque

/-!
# Tests: robots

An arm of length 1 turns by one radian, from the first axis; the inertia of a link, and
the end of an arm with errors and its speed;
the fields around a robot.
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
-- Also clear when the joint is up to 1/4 from its path, but not for an error of 2.
#guard arm "[0,-1,0]" halves ",\"jointErrors\":[\"1/4\"]"
#guard !arm "[0,-1,0]" halves ",\"jointErrors\":[2]"
#guard !arm "[0,-1,0]" halves ",\"jointErrors\":[\"-1/4\"]"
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

/-- Whether the end of an arm of length 500 stays within `tolerance` of `target`, when its joint has
an error of 1/1000 (1/2 at the end) and its length one of 1/10. -/
meta def reach (target tolerance : String) : Bool :=
  (verifyRobotPoseJson s!"\{\"kind\":\"robot-pose\",\"joints\":[\"turn\",\"length\"],\
    \"errors\":[\"1/1000\",\"1/10\"],\"frames\":[\{\"name\":\"arm\",\"moves\":[\
    \{\"hinge\":\{\"axis\":\"z\",\"joint\":0}},\{\"slide\":\{\"axis\":\"x\",\"joint\":1}}]}],\
    \"points\":[\{\"name\":\"tip\",\"frame\":\"arm\",\"at\":[500,0,0]}],\
    \"poses\":[\{\"joints\":[0,0],\"targets\":[[{target}]]}],\
    \"tolerance\":\"{tolerance}\"}").isOk

#guard reach "500,0,0" "61/100"
#guard !reach "500,0,0" "59/100"
-- The target is 1 away: this counts too.
#guard reach "501,0,0" "161/100"
#guard !reach "501,0,0" "159/100"

/-- Whether the end of an arm of length 1 stays below `speed` while the arm turns by one radian in
the time 2, and a second joint at its end turns by `back` the other way. -/
meta def speed (speed back more : String) : Bool :=
  (verifyRobotSpeedJson s!"\{\"kind\":\"robot-speed\",\"joints\":[\"a\",\"b\"],\
    \"frames\":[\{\"name\":\"arm\",\"moves\":[\{\"hinge\":\{\"axis\":\"z\",\"joint\":0}},\
    \{\"shift\":[\"1/2\",0,0]},\{\"hinge\":\{\"axis\":\"z\",\"joint\":1}}]}],\
    \"points\":[\{\"name\":\"tip\",\"frame\":\"arm\",\"at\":[\"1/2\",0,0],\
    \"speed\":\"{speed}\"}],\"pieces\":[\{\"joints\":[[0,1],[0,{back}]],\"time\":2,\
    \"cuts\":[6{String.join (List.replicate 63 ",6")}]}]{more}}").isOk

-- Turning as one: 1 radian in the time 2 at the distance 1.
#guard speed "51/100" "0" ""
#guard !speed "49/100" "0" ""
-- The second joint turns back: the outer half only moves along, and the speeds do not add up.
#guard speed "26/100" "-1" ""
#guard !speed "24/100" "-1" ""
-- Limits of the joints.
#guard speed "1" "-1" ",\"jointSpeeds\":[\"1/2\",\"1/2\"],\"jointAccelerations\":[0,0]"
#guard !speed "1" "-1" ",\"jointSpeeds\":[\"1/2\",\"1/3\"]"

/-- Whether the fields are wide enough for a person of speed 2, a reaction of 1/10 and a
deceleration of 5, with an error of 1/20 and a clearance of 1/10. -/
meta def fields (fields : String) : Bool :=
  (verifyRobotSeparationJson s!"\{\"kind\":\"robot-separation\",\"personSpeed\":2,\
    \"reaction\":\"1/10\",\"deceleration\":5,\"error\":\"1/20\",\"clearance\":\"1/10\",\
    \"fields\":[{fields}]}").isOk

-- From 1/2 it stops in 1/5 and moves by 3/40: 1/10 + 1/20 + 2/5 + 3/40 = 5/8.
#guard fields "{\"distance\":\"5/8\",\"speed\":\"1/2\"}"
#guard !fields "{\"distance\":\"62/100\",\"speed\":\"1/2\"}"
-- From 3/2 to 1/2: 3/10 and 7/20, so 5/8 + 1/10 + 3/5 + 7/20 = 67/40.
#guard fields "{\"distance\":\"67/40\",\"speed\":\"3/2\"},{\"distance\":\"5/8\",\"speed\":\"1/2\"}"
#guard !fields "{\"distance\":\"167/100\",\"speed\":\"3/2\"},{\"distance\":\"5/8\",\"speed\":\"1/2\"}"
-- The speeds must not grow towards the robot.
#guard !fields "{\"distance\":9,\"speed\":\"1/4\"},{\"distance\":\"5/8\",\"speed\":\"1/2\"}"

/-- Whether a level arm of mass 2, with its centre at 1/2 and the moment 1/6 about it, needs at most
`limit` at its joint while the angle follows `path` during 1/10 of time. Downwards is positive. -/
meta def heavy (path limit : String) : Bool :=
  (verifyRobotTorqueJson s!"\{\"kind\":\"robot-torque\",\"joints\":[\"a\"],\
    \"frames\":[\{\"name\":\"arm\",\"moves\":[\{\"hinge\":\{\"axis\":\"y\",\"joint\":0}}]}],\
    \"links\":[\{\"name\":\"arm\",\"frame\":\"arm\",\"mass\":2,\"centre\":[\"1/2\",0,0],\
      \"inertia\":\{\"xx\":0,\"yy\":\"1/6\",\"zz\":\"1/6\",\"xy\":0,\"xz\":0,\"yz\":0}}],\
    \"gravity\":[0,0,-10],\"torques\":[{limit}],\
    \"pieces\":[\{\"joints\":[{path}],\"time\":\"1/10\",\"cuts\":[0]}]}").isOk

-- At rest: 2 · 10 · 1/2 = 10.
#guard heavy "[0]" "\"1001/100\""
#guard !heavy "[0]" "\"999/100\""
-- Starting upwards with the acceleration 1/50: (1/6 + 2/4) / 50 = 1/75 more.
#guard heavy "[0,0,\"-1/10000\"]" "\"1002/100\""
#guard !heavy "[0,0,\"-1/10000\"]" "\"1001/100\""

end Englib.Tests.Robotics
