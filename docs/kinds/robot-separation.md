# Distance between a robot and a person

| `kind` | Claim |
|---|---|
| `"robot-separation"` | a robot slows down in steps, and stands still before a person who comes nearer is too near |

A sensor measures how near a person is. In the widest field the robot may move fast, in the next one more
slowly, and from the nearest one it stops. Each step takes time, and the person keeps moving.

```json
{ "kind": "robot-separation", "unit": "m", "personSpeed": 2, "reaction": "1/10",
  "deceleration": 5, "error": "1/20", "clearance": "1/10",
  "fields": [ { "distance": 2, "speed": "3/2" }, { "distance": "4/5", "speed": "1/2" } ] }
```

- `personSpeed`: the largest speed of a person.
- `reaction`: from the moment the person is near until the robot starts to brake, with the time of the
  sensor and of the controller. `deceleration`: the least of any point of the robot, in every position and
  with every load.
- `error`: the largest error of the measured distance. `clearance`: the distance to keep until the robot
  stands still.
- `fields`, from the widest to the nearest: the measured `distance` at which the robot starts to slow, and
  the largest `speed` of any point of the robot until then
  ([`robot-speed`](robot-speed.md) proves it for a path). In place of `reaction` and `deceleration`, a
  field can have `measured`: the largest `time` (reaction included) and `travel` to slow to the speed of the
  next field.

**What is checked**, in exact numbers: from each field, the robot has the speed of the next one before the
person is measured there; from the nearest field, it stands still before the person is nearer than the
clearance. The first part is easy to forget: fields that are each wide enough to stop can still fail
together.

Verdict: `separation-kept`. A refusal names the field, the distance that it needs, and what the distance is
made of.

Schema: [`schemas/robot-separation.schema.json`](../../schemas/robot-separation.schema.json); definitions:
`Englib/Control/Robotics/Separation.lean`, `Englib/Cert/Control/RobotSeparation.lean`.

**In Python**: `robot_separation_certificate(person_speed=..., speeds=..., reaction=...,
deceleration=..., error=..., clearance=...)` computes the smallest distances that are enough; with
`distances`, it takes yours.

**What it proves**: for every motion of a point of the person, not faster than `personSpeed`, and of a
point of the robot that reacts and brakes as stated, the distances above (`VerifiedRobotSeparation.stops`,
`slows`). The travel while braking is proved from the speed (`travel_le`).

**What it does not prove**: that the sensor sees every person, or that the inputs are right. After the
robot stands still, a person can still walk up to it. This is the physics: it is **not** the
formula of a standard, which may ask for more. It does not replace the risk assessment.
