# Speeds of a robot over a motion

| `kind` | Claim |
|---|---|
| `"robot-speed"` | points of a robot, and its joints, stay within their largest speeds and accelerations at every time of a motion |

The speed of a tool comes from all the joints at once. Each joint can be within its limit while the tool is
too fast, and a log shows only some moments. This certificate covers **every** time of the motion.

```json
{ "kind": "robot-speed", "unit": "m", "joints": ["shoulder"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "z", "joint": 0 } } ] } ],
  "points": [ { "name": "tip", "frame": "arm", "at": [1, 0, 0], "speed": "1/4" } ],
  "pieces": [ { "joints": [[0, 1]], "time": 5, "cuts": [0] } ],
  "jointSpeeds": [1] }
```

- `joints`, `frames`: as in [`robot-clearance`](robot-clearance.md); angles in radians.
- `points`: each with the largest `speed` allowed. No point between the corners of a tool is faster than
  all of them, so the corners are enough.
- `pieces`: for each joint a polynomial, as in `robot-clearance`, and the `time` that the piece takes.
  `cuts` says how often the piece is halved to get each part, in the order of time.
- `jointSpeeds`, `jointAccelerations` (optional): the largest size for each joint.
- `jump`, `speedJump` (default 0): how much a joint, or its speed, may jump between pieces. A jump of
  the speed needs an acceleration without limit, so `speedJump` is checked when accelerations are.
- `unit`, `timeUnit` (default `s`): for the messages.

**How it is checked.** For each part, the checker computes the velocity of each point with the joints in
the middle of the part, as a vector, on whole numbers. It adds how much the velocity can change during the
part, because the joints move and because their speeds change.

Verdict: `speed-within-limits`. A refusal names the time, and the point or the joint.

Schema: [`schemas/robot-speed.schema.json`](../../schemas/robot-speed.schema.json); definitions:
`Englib/Control/Robotics/Speed.lean`, `Englib/Cert/Control/RobotSpeed.lean`.

**In Python**: `robot_speed_certificate(joints=..., frames=..., pieces=..., times=..., points=...,
joint_speeds=..., joint_accelerations=...)` looks for the parts. When a limit is passed, it raises
`RobotTooFast` with the time and the speed.

**What it proves**: at every time of every piece, the position of each point has a derivative, and its size
is at most the limit (`VerifiedRobotSpeed.speed_le`); the same for the speed and the acceleration of each
joint (`joint_speed_le`, `joint_acceleration_le`).

**What it does not prove**: that the robot follows the path. The real speed can be higher while the
controller catches up. It does not say which speed is safe near people: that limit is an input, from
your risk assessment and the standards for robots.
