# Linkage certificates

| `kind` | Claim |
|---|---|
| `"linkage"` | a planar mechanism turns without blocking, and keeps its limits at every angle of the crank |

A `linkage` certificate describes a planar mechanism moved by a crank: a four-bar linkage, a
slider-crank, a wiper drive with several loops. The usual way to check one is to compute its
position at many angles. This certificate speaks of **every** angle of a range or of a full turn,
and of one continuous motion between them.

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
| `paths` | list, optional | wanted paths of points, see below |

**Points.** Each has a `name` and one of:

* `"fixed": [x, y]`: a point that does not move;
* `"around": "A", "at": [u, v]`: a point of the crank, which turns around the fixed point `A`; `at` is
  its place seen from `A` when the crank is at 0°;
* `"start": [x, y]`: a moving joint, with its approximate position at the first angle. This position
  chooses between the two ways to assemble the mechanism;
* `"on": ["P", "Q"], "at": [a, b]`: a point of the body that carries `P` and `Q`: `P + a (Q − P)`, plus
  `b` times `Q − P` turned by 90° counter-clockwise.

Links and guides together must be two for each moving joint.

**Tolerances.** A `tolerance` says how much a real mechanism may differ from the drawing. It is
optional, and the claim then holds for **every** mechanism within the tolerances:

* on a link: its `length` ± `tolerance`;
* on a `fixed` point: each of its two coordinates ± `tolerance`;
* on an `around` point, a pin of the crank: its distance from the centre ± `tolerance`. Its
  direction is taken as exact, because it says where the crank is at 0°;
* on a guide: each coordinate of `through` ± `tolerance`; its direction is taken as exact.

The sizes are unknown but constant in time. This is not play in the pins, which would change during
a turn. `startWithin` must be larger than the joints move by the tolerances. The checker is slightly
cautious, because it adds up the worst effect of each size: leave a little room. For an angle limit
the room is larger, up to about twice the size of the effect. The method works for tolerances up to
a few thousandths of the lengths; above that it refuses, also when the mechanism is good. Close to a
dead position (transmission angles below some 20°) even small tolerances may not be proved.

**Limits.** Each has a `name`, a `type`, `points`, and `min`, `max` or both:

* `"distance"` of two points (one may be an obstacle that does not move);
* `"position"` of one point along a `direction` (its scalar product with this vector);
* `"angle"` at the second of three points, from 0 to 180 degrees; its two sides must be links, or join
  fixed points. The transmission angle of a four-bar linkage is one.

**Extreme values.** A limit with `max` alone may add `reaches` and `between: [a, b]`: over a full
turn, the greatest value of the quantity is at least `reaches`, and it is taken at some angle of the
crank between `a` and `b` degrees. With `min` alone the same is said of the least value. So `max`
and `reaches` enclose the end of a stroke or of a swing, and `between` encloses its dead centre.

**Paths.** Each has a `name`, a `point`, the distance `within` which the point must stay, and
`corners`: the path goes straight from each corner to the next.

* Corners `[x, y]`: at every angle the point is near some place on the path. `between: [a, b]` asks
  this for a part of the turn only (angles from 0 to 720 degrees).
* Corners `[angle, x, y]`: at every angle from the first to the last, the point is near the place
  that belongs to this angle, which goes evenly from each corner to the next.

A curved path needs enough corners: arcs are not a type of their own. Add the distance between the
arc and its corners to what you allow. Paths and `reaches` need a full turn of the crank.

**From the textbook to this page.** Where the classical notions are:

| Notion | Where |
|---|---|
| Loop closure equations | `links`, `guides`; theorem `VerifiedLinkage.repeats` |
| Freudenstein's equation | theorem `FourBar.freudenstein` (an equivalence); no certificate needed |
| Grashof's rule; which link turns | theorems `FourBar.grashof`, `turns_iff`, `crank_rocker`, `double_crank`, `double_rocker`; a certificate proves it for one given mechanism, also with several loops |
| Transmission angle | limit of type `"angle"`; theorem `FourBar.transmission` |
| Toggle or dead positions, where the crank blocks | none in the turn: `repeats` proves that no position is singular; a refusal gives the angle; theorems `FourBar.not_flat_of_lt`, `exists_flat_of_eq` |
| Dead centres of a slider or a rocker, stroke, swing | limit with `reaches` and `between`; theorem `VerifiedLinkage.follows` |
| Coupler curve | point with `on`; `paths`; Python `linkage_positions` draws it |
| Function or path generation | `paths` with an angle at each corner checks a design; finding one is not covered |
| Inversion (another link fixed) | write the mechanism with that link fixed; for four bars, `FourBar.grashof` covers all four |
| Tolerances of lengths | `tolerance`; theorem `VerifiedLinkage.repeats_within` |
| Play in the pins | not covered |
| Velocities, accelerations, pin forces, motor torque (kinetostatics) | [`linkage-forces`](linkage-forces.md) |
| Flywheel, start and stop, speed that varies with the load | not covered: the crank has a constant speed |
| Balancing | not covered as a claim; limits on the forces in the fixed pins show its effect |
| Cams, gears, belts | not covered |
| Mechanisms in space, general multibody dynamics | not covered |

The theorems named `FourBar` are in `Englib/Mechanical/Linkage/FourBar.lean`. They hold for any
real lengths and use the direction of each statement as it is written there: `grashof` and
`freudenstein` are equivalences. With equality in Grashof's rule every angle can be reached, but the
linkage has a dead position on the way, where it may change to its other branch; the certificate is
then refused.

**What it proves.** For a full turn (`VerifiedLinkage.repeats`), there is one motion of the joints
for all angles, continuous, that comes back to its start after each turn. At every angle:

* the loops close: every link has its length, and every guided point is on its line;
* the position is not singular: the crank decides how the joints go on, so the mechanism cannot jump
  to its other branch or block;
* every limit holds.

With tolerances, `repeats_within` (and `moves_within` for a range of angles) says this for each
mechanism whose sizes are within them; different mechanisms have different motions.

The motion also keeps every wanted path and takes its extreme values where it is said
(`VerifiedLinkage.follows`, and `follows_within` with tolerances).

Any continuous motion with the same start is this one. For a range of angles
(`VerifiedLinkage.moves`) the same holds between the first and the last angle.

**How.** The checker follows the motion itself, from `start`. It cuts the turn into pieces, and on
each it writes the joints as polynomials in `t = tan (θ/2)`, computed in floating point. With exact
fractions it then proves that a thin tube around these polynomials holds exactly one position for
every angle, and that the end of each tube lies in the next one. `cos θ` and `sin θ` are fractions
in `t`, so no table of sines is trusted.

**Refusals.** The message gives the angle of the crank where a limit breaks, with the value, or the
angle that the crank cannot pass.

**Limits of the claim.** Rigid links and pins without play, in one plane. Two links may hit each
other between the points that you name: ask for the distances that matter. Nothing is said about
forces.

**Producing one.** The Python helper `linkage_certificate` writes the certificate and first turns
the crank in steps, to find a broken limit early. `linkage_positions` gives the points at each step,
for a drawing. `path_distance` tells how far a point is from a wanted path. `linkage_variant` gives
one mechanism within the tolerances. `examples/python/linkage.py` has a four-bar linkage and a
piston with tolerances, both solved by hand, a pump with a slider, and a wiper drive with two loops.
`examples/python/coupler_curve.py` has a linkage that draws a straight line, and both ends of the
stroke of a piston, all solved by hand.
