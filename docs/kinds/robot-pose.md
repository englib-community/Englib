# Accuracy of a robot

| `kind` | Claim |
|---|---|
| `"robot-pose"` | points of a robot's tool stay within a tolerance of their targets for every combination of the errors of its joints and lengths |

A simulation with random errors shows only the combinations that it tried. This certificate covers all of
them.

```json
{ "kind": "robot-pose", "unit": "mm", "joints": ["shoulder", "length"],
  "errors": ["1/10000", "1/20"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "z", "joint": 0 } },
                                          { "slide": { "axis": "x", "joint": 1 } } ] } ],
  "points": [ { "name": "tip", "frame": "arm", "at": [500, 0, 0] } ],
  "poses": [ { "joints": [0, 0], "targets": [[500, 0, 0]] } ],
  "tolerance": "1/5" }
```

- `joints`, `frames`: as in [`robot-clearance`](robot-clearance.md); angles in radians.
- `errors`: the largest error of each joint. A length or a mounting angle with an error is a joint too: a
  `slide` or a `hinge` with the value 0 in every pose.
- `points`: points of the tool or of the part. Three points, not on a line, also fix its direction.
- `poses`: the value of each joint, and where each point should be (`targets`, from the base).
- `tolerance`: the largest distance allowed between a point and its target.

**How it is checked.** The checker places each point with the joints at their values, on a grid of
1/262144 of the unit (so use millimetres, not metres). Then it adds what each error can do: for a hinge,
the angle times the distance from its axis. The distance from the target is in the sum too, so a
wrong target or a wrong model of the robot is found as well.

Verdict: `pose-within-tolerance`, with the worst point and the joints that add most. A refusal names
the pose, the point, and the three largest shares: these are the errors to reduce first.

Schema: [`schemas/robot-pose.schema.json`](../../schemas/robot-pose.schema.json); definitions:
`Englib/Control/Robotics/Pose.lean`, `Englib/Cert/Control/RobotPose.lean`.

**In Python**: `robot_pose_certificate(joints=..., errors=..., frames=..., points=..., poses=...,
tolerance=...)`. Without `targets`, they are where the points are when there are no errors
(`tool_points`). `robot_from_urdf` gives the joints and the frames of a robot description; its
lengths are in metres.

**What it proves**: in every pose, for all values of the joints within their errors, every point is
within the tolerance of its target (`VerifiedRobotPose.near`).

**What it does not prove**: that the errors are as small as stated: they come from measurements. Bending,
play and heat count only if they are in the errors. The bound adds the errors as if all pushed the
same way, so a refusal does not prove that the tolerance can be missed.
