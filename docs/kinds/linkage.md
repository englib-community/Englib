# Linkage certificates

| `kind` | Claim |
|---|---|
| `"linkage"` | a planar mechanism turns without blocking, and keeps its limits at every angle of the crank |

A `linkage` certificate describes a planar mechanism moved by a crank: a four-bar linkage, a
slider-crank, a wiper drive with several loops. The usual way to check one is to compute its position
at many angles. This certificate speaks of **every** angle of a range or of a full turn, and of one
continuous motion between them.

Schema: [`schemas/linkage.schema.json`](../../schemas/linkage.schema.json); definitions:
`Englib/Mechanical/Linkage.lean`, `Englib/Core/Equations/Tube.lean`,
`Englib/Cert/Mechanical/Linkage.lean`.

| Field | Type | Meaning |
|---|---|---|
| `points` | list | the points of the mechanism, see below; each after the points that it names |
| `links` | list | `from`, `to`, `length`: two points at a fixed distance |
| `guides` | list, optional | `point`, `through`, `direction`: a point that slides on a line |
| `turn` | `from`, `to` | angles of the crank in degrees; a full turn when `to` = `from` + 360 |
| `startWithin` | length | at the first angle, the joints lie within this of their `start` |
| `limits` | list, optional | what must hold at every angle, see below |

**Points.** Each has a `name` and one of:

* `"fixed": [x, y]`: a point that does not move;
* `"around": "A", "at": [u, v]`: a point of the crank, which turns around the fixed point `A`; `at` is
  its place seen from `A` when the crank is at 0°;
* `"start": [x, y]`: a moving joint, with its approximate position at the first angle. This position
  chooses between the two ways to assemble the mechanism;
* `"on": ["P", "Q"], "at": [a, b]`: a point of the body that carries `P` and `Q`: `P + a (Q − P)`, plus
  `b` times `Q − P` turned by 90° counter-clockwise.

Links and guides together must be two for each moving joint.

**Limits.** Each has a `name`, a `type`, `points`, and `min`, `max` or both:

* `"distance"` of two points (one may be an obstacle that does not move);
* `"position"` of one point along a `direction` (its scalar product with this vector);
* `"angle"` at the second of three points, from 0 to 180 degrees; its two sides must be links, or join
  fixed points. The transmission angle of a four-bar linkage is one.

**What it proves.** For a full turn (`VerifiedLinkage.repeats`), there is one motion of the joints
for all angles, continuous, that comes back to its start after each turn. At every angle:

* the loops close: every link has its length, and every guided point is on its line;
* the position is not singular: the crank decides how the joints go on, so the mechanism cannot jump
  to its other branch or block;
* every limit holds.

Any continuous motion with the same start is this one. For a range of angles
(`VerifiedLinkage.moves`) the same holds between the first and the last angle.

**How.** The checker follows the motion itself, from `start`. It cuts the turn into pieces, and on
each it writes the joints as polynomials in `t = tan (θ/2)`, computed in floating point. With exact
fractions it then proves that a thin tube around these polynomials holds exactly one position for
every angle, and that the end of each tube lies in the next one. `cos θ` and `sin θ` are fractions in
`t`, so no table of sines is trusted.

**Refusals.** The message gives the angle of the crank where a limit breaks, with the value, or the
angle that the crank cannot pass.

**Limits of the claim.** Rigid links and pins without play, in one plane. Two links may hit each
other between the points that you name: ask for the distances that matter. Nothing is said about
forces.

**Producing one.** The Python helper `linkage_certificate` writes the certificate and first turns the
crank in steps, to find a broken limit early. `linkage_positions` gives the points at each step, for
a drawing. `examples/python/linkage.py` has a four-bar linkage with whole numbers, solved by hand, a
pump with a slider, and a wiper drive with two loops.
