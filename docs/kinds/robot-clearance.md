# Clearance of a robot over its motion

| `kind` | Claim |
|---|---|
| `"robot-clearance"` | the bodies of a robot keep a distance from each other and from what is around them at every time of a motion |

Looking at positions along a path can miss a collision between two of them. This certificate covers
**every** time. It holds for one arm, for two arms, for a gripper or a mobile base: everything that
joints carry.

```json
{ "kind": "robot-clearance", "unit": "m", "joints": ["shoulder"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "z", "joint": 0 } } ] } ],
  "bodies": [ { "name": "arm", "frame": "arm", "points": [[0,0,0],[1,0,0]], "radius": "1/20" },
              { "name": "post", "points": [[0,-1,0]], "radius": "1/10" } ],
  "pieces": [ { "joints": [[0, 1]], "cuts": [ { "depth": 1 }, { "depth": 1 } ] } ],
  "clearance": "1/10" }
```

- `frames`: each starts from the base, or from an earlier frame (`on`), and makes `moves` in order:
  `shift` (three lengths), `turn` (a fixed angle), `hinge` (a joint that turns) and `slide` (a joint
  that moves along an axis). Axes are `"x"`, `"y"` or `"z"` of the frame reached so far; angles are
  in radians. `joint` is the number of the joint in `joints`, from 0.
- `bodies`: every point within `radius` of the convex hull of `points`, which are given in the
  `frame` (the base if absent). One point makes a sphere, two a capsule, eight a box.
- `pieces`: the motion. In each piece a time runs from 0 to 1, and each joint follows a polynomial of
  it (coefficients by rising powers): `[a, b - a]` goes straight from `a` to `b`, and a spline has
  four coefficients. From one piece to the next, a joint may jump by at most `jump` (default 0).
- `jointErrors`: how far each joint of the real robot can be from its path at any time (default 0). The
  clearance is then proved for **every** motion that stays this near, so it covers tracking errors and
  delays.
- `cuts`: how the checker halves the piece, in the order of time: `depth` 0 is the whole piece, 1 a
  half, 2 a quarter. `planes` gives, for bodies `a` and `b` (numbers in `bodies`, from 0), a
  direction `n` from `b` towards `a`. The checker finds most directions by itself.
- `mayTouch`: pairs of names that are not checked, such as links joined by a joint. The verdict lists
  them. Pairs on the same frame, and pairs that do not move, are left out as well.
- `limits` (optional): the least and the greatest value of each joint, checked at every time too.

**How it is checked.** For each part, the checker places the corners of every body at the middle of
the part, on whole numbers. To each corner it adds how far it can be from there during the part: for
each joint, the angle that the joint can still turn times the distance from its axis. Then it needs a
plane between the two bodies with room for these distances, both radii and the clearance. The work
grows with the number of moving bodies times the number of bodies, and with the number of parts.

Verdict: `motion-clear`. A refusal names the part of the motion and the two bodies, or the joint.

Schema: [`schemas/robot-clearance.schema.json`](../../schemas/robot-clearance.schema.json);
definitions: `Englib/Control/Robotics/Motion.lean`, `Englib/Cert/Control/RobotClearance.lean`.

**In Python**: `robot_clearance_certificate(joints=..., frames=..., bodies=..., pieces=...,
clearance=...)` looks for the cuts and the planes; when two bodies are too near, it raises
`RobotTooNear` with their names and the time. `robot_from_urdf` reads the joints, the frames, the
limits and the `collision` shapes of a robot description (boxes, spheres, and cylinders as capsules; for
a mesh, give capsules around it). `joint_path` makes the pieces from waypoints, `spline_path` from a
spline of scipy.

**Several robots, and things that move**: put them in one certificate. A cart or another obstacle is a body
on `slide` and `hinge` joints, with its path as their polynomials. `robot_at` copies a robot to another
place, `same_clock` joins plans with different timings, and `delay_errors` gives the `jointErrors` for
robots that can be early or late.

**What it proves**: at every time of every piece, no point of one body is nearer than `clearance` to a
point of the other, for every pair that is checked (`VerifiedRobotClearance.apart`), and the path of
every joint is within its limits (`VerifiedRobotClearance.within`).

**What it does not prove**: that the bodies hold the real links, cables and tools; that the robot
stays as near to its path as `jointErrors` says (measure it); that an obstacle follows its own path; where
a person is (see [`robot-separation`](robot-separation.md)); or that the robot is safe to work with. That needs a risk assessment and the
standards for robots.

The idea of a clearance at some times and a bound of the motion between them is known in robotics:
see [LARC](https://arxiv.org/abs/2608.29767) for a recent method in floating point. Certificates by
sums of squares also exist, for paths ([arXiv:2310.16603](https://arxiv.org/abs/2310.16603)) and for
whole regions ([arXiv:2302.12219](https://arxiv.org/abs/2302.12219)).
