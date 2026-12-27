# Linkage-forces certificates

| `kind` | Claim |
|---|---|
| `"linkage-forces"` | the pin forces and the motor torque of a planar mechanism stay within limits at every angle |

A `linkage-forces` certificate asks what the pins, the guides and the motor of a mechanism must
bear while its crank turns at a constant speed: the classical kinetostatics of a slider-crank or of
a four-bar linkage. A calculation every 5 or 10 degrees can step over a short peak, for example when
the valve of a compressor opens. This certificate speaks of **every** angle, and of every speed of a
range.

Schema: [`schemas/linkage-forces.schema.json`](../../schemas/linkage-forces.schema.json);
definitions: `Englib/Mechanical/Linkage/Speed.lean`, `Englib/Mechanical/Linkage/Force.lean`,
`Englib/Cert/Mechanical/Linkage/Force.lean`.

The mechanism (`points`, `links`, `guides`, `turn`, `startWithin`, `limits`) is written as in a
[`linkage`](linkage.md) certificate, over a full turn and without `tolerance`: the forces are those
of the nominal sizes. Use metres, kilograms, seconds and newtons.
The other fields:

| Field | Type | Meaning |
|---|---|---|
| `speed`, `unit` | two numbers; `"rad/s"`, `"Hz"` or `"rpm"` | lowest and highest speed of the crank, counter-clockwise |
| `gravity` | two numbers, optional | for example `[0, -9.81]`; none when left out |
| `bodies` | list | the rigid bodies, see below |
| `loads` | list, optional | known forces and couples, see below |
| `forceLimits` | list | what must hold, see below |

**Bodies.** Each has a `name`, and optionally `mass`, `centre` (of mass) and `inertia` (about it).
Leave out all three for a body without mass.

* The crank: `points` lists its fixed centre and its pins. There is one. `centre` is its place when
  the crank is at 0°, seen from the centre of rotation.
* A rod: `points` starts with the two ends `P`, `Q` of a link. Other points must be fixed to it.
  `centre: [a, b]` stands for `P + a (Q − P)`, plus `b` times `Q − P` turned by 90°.
* A sliding body (a piston): `slides` names its point on a guide. It does not turn.

Bodies that share a point are joined there by a pin without friction. A fixed point joins its body
to the frame. When more than two bodies share a point, each has its own force from the pin. A guide
pushes across its line and keeps its body from turning. The motor drives the crank with a torque.

**Loads.** Each acts on a `body`: a `force` at one of its points (`at`, or its centre of mass), or a
couple (`moment`). A `table` of pairs `[angle, factor]`, from 0 to 360 degrees of the crank, makes
the load vary: the factor is linear between two angles, and jumps where an angle is given twice. At
a jump, the limits are proved for both values.

**Limits.** Each has a `name`, a `type` and `max` (or `min`):

| `type` | Given by | Quantity |
|---|---|---|
| `"pin-force"` | `body`, `point` | size of the force that the pin puts on the body (N) |
| `"guide-force"` | `body` | size of the push of the guide (N) |
| `"guide-moment"` | `body` | couple of the guide (N m), `min`, `max` or both |
| `"torque"` | | torque of the motor (N m), `min`, `max` or both |
| `"speed"`, `"acceleration"` | `point` | size of the velocity (m/s) or acceleration (m/s²) |
| `"turning-speed"`, `"turning-acceleration"` | `body` | of a rod (rad/s, rad/s²) |

**What it proves** (`VerifiedLinkageForces.forces`). There is the motion of the joints that a
`linkage` certificate gives, over all turns. For every speed `ω` of the range, with the crank at the
angle `ω t`:

* the joints have velocities and accelerations: they are proved to be the first and the second
  derivative in time of the motion, not computed from a formula that must be trusted;
* at every time there is **exactly one** set of pin forces, guide reactions and motor torque that
  obeys the equations of Newton and Euler for every body: mass times acceleration of the centre of
  mass = sum of the forces, moment of inertia times angular acceleration = sum of the moments about
  the centre of mass;
* these forces keep every limit.

The forces are unique because the matrix of these equations is shown to have an inverse at every
angle. When it has none (a mechanism held twice), the certificate is refused.

**How.** Over a part of the turn, the checker writes positions, velocities, accelerations and
forces as polynomials in one variable with an error (Taylor models in whole numbers). Forces are
linear in the square of the speed, so the two ends of the range of speeds are enough.

**Refusals.** The message gives the largest value of the limit that breaks and the angle of the
crank.

**Limits of the claim.** Rigid bodies in one plane; pins without friction and without play; a
constant speed of the crank, so the torque is the one that keeps it constant, not that of a real
motor with a flywheel. Loads depend on the angle of the crank only, not on speed or position. Shaft
bending, impacts and wear are not covered.

**Producing one.** The Python helper `linkage_forces_certificate` writes the certificate, and
`linkage_forces` computes the forces at sampled angles, for a drawing.
`examples/python/linkage_forces.py` has a slider-crank solved by hand and a small compressor whose
force peak lies between two steps of 5 degrees.
