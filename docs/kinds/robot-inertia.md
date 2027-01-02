# Mass and inertia of robot links

| `kind` | Claim |
|---|---|
| `"robot-inertia"` | a real body can have the mass, the centre of mass and the inertia given for each link of a robot |

A robot description (URDF) gives each link a mass and six numbers of inertia. Simulations and
controllers use them as they are. Exports in other units, and values fitted to measured torques, often
belong to no body at all.

```json
{ "kind": "robot-inertia",
  "links": [ { "name": "forearm", "mass": 2, "centre": [0, 0, "1/5"],
               "inertia": { "xx": "3/100", "yy": "3/100", "zz": "1/200",
                            "xy": 0, "xz": 0, "yz": 0 },
               "box": { "low": ["-1/10", "-1/10", 0], "high": ["1/10", "1/10", "2/5"] } } ] }
```

- `mass`: positive. `centre`: the centre of mass.
- `inertia`: the matrix **about the centre of mass**, in the axes of `centre`. The signs are those of
  URDF: `xy` is minus the sum of `m x y`.
- `box` (optional): the corners of a box, in the same axes, that holds the link.

Use units that fit together, such as kg, m and kg m².

**What is checked**, in exact numbers: the second moments of the mass (half the trace of the matrix,
minus the matrix) are positive semidefinite. This implies that no moment is more than the sum of the
other two, and it also covers the products of inertia. With a box, along each axis, the centre is in the
box, and the second moment is at most `mass × (centre - low) × (high - centre)`: the most that a mass
in the box can have.

Verdict: `inertia-possible`. A refusal names the link and the reason.

Schema: [`schemas/robot-inertia.schema.json`](../../schemas/robot-inertia.schema.json); definitions:
`Englib/Control/Robotics/Inertia.lean`, `Englib/Cert/Control/RobotInertia.lean`.

**In Python**: `robot_inertia_certificate(links_from_urdf("robot.urdf"))`. The box comes from the
collision shapes; a link with a mesh gets none until you add it.

**What it proves**: for each link there are masses, none of them negative, with exactly these values
(`VerifiedRobotInertia.exists_body`), and a refused link has none within its box
(`RobotLink.not_body_of_miss`).

**What it does not prove**: that these are the values of your robot. A possible inertia can still be
wrong: weigh the link, or measure it. The box test is necessary, not sufficient, because it looks at one
axis at a time. Without a box, the verdict names the links whose size is not checked.

The condition is from P. M. Wensing, S. Kim and J.-J. E. Slotine,
[*Linear matrix inequalities for physically consistent inertial parameter
identification*](https://arxiv.org/abs/1701.04395) (2018).
