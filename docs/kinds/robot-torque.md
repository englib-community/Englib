# Torques that a robot needs for a motion

| `kind` | Claim |
|---|---|
| `"robot-torque"` | at every time of a motion, no joint of a robot needs more than its largest torque to move the links against gravity |

A joint that can hold the arm in every waypoint can still be too weak on the way: gravity, accelerations
and the motion of the other joints add up. The check covers every time, not only samples.

```json
{ "kind": "robot-torque", "joints": ["shoulder"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "y", "joint": 0 } } ] } ],
  "links": [ { "name": "arm", "frame": "arm", "mass": 2, "centre": ["1/2", 0, 0],
    "inertia": { "xx": "1/100", "yy": "1/6", "zz": "1/6", "xy": 0, "xz": 0, "yz": 0 } } ],
  "gravity": [0, 0, "-981/100"], "torques": [11],
  "pieces": [ { "joints": [[0, 1]], "time": 5, "cuts": [1, 1] } ] }
```

- `joints`, `frames`: as in [`robot-clearance`](robot-clearance.md).
- `links`: the `mass`, the `centre` of mass and the `inertia` about it, along the axes of the `frame` that
  carries the link, as in [`robot-inertia`](robot-inertia.md). Add the load as a link.
- `gravity`: along the axes of the base.
- `torques`: the largest of each joint (a force for a sliding joint), in both directions.
- `pieces`, `jump`, `speedJump`: as in [`robot-speed`](robot-speed.md).

Use units that fit together, such as kg, m, s and N m. Lengths are rounded to about 0.000004 of the unit
of length, and the rounding counts against the certificate. For a robot whose limits are far below 1 N m,
mm and N mm are better.

**What is checked**: a real body can have the mass and inertia of each link. Seven masses at points then
stand for it, with exactly the same mass, centre and inertia. On each part of the motion, intervals bound
the acceleration of every mass and its lever at each joint; the sum of mass × (acceleration − gravity) ×
lever is the torque.

Verdict: `torque-within-limits`. A refusal names the joint, the time and the torque. With the original
`cuts`, a changed certificate can also be refused because a part is too long for the proof.

Schema: [`schemas/robot-torque.schema.json`](../../schemas/robot-torque.schema.json); definitions:
`Englib/Control/Robotics/Torque.lean`, `Englib/Cert/Control/RobotTorque.lean`.

**In Python**: `masses_from_urdf(path)` reads joints, frames and links from a robot description;
`robot_torque_certificate(...)` finds the `cuts`, or raises `RobotTooWeak` with the joint and the
time; `joint_torques(...)` gives the torques at chosen times.

**What it proves**: `VerifiedRobotTorque.torque_le`, for the exact motion and every time of every piece.
`Robot.power` proves that the torques times the speeds of the joints are the change of the energy of the
masses, so no force is missing for rigid links.

**What it does not prove**: that the masses are right, or that the robot follows the path. Friction, the
inertia of the motors and gears, and contact are **not** included: lower the limits by what they take. Heat
in the motors over many cycles is another check.
