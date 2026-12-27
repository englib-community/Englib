# Contact with dry friction certificates

| `kind` | Claim |
|---|---|
| `"friction-contact"` | contact forces with dry friction can balance rigid bodies under every load in a range, or no such forces exist; force closure of a grasp or a fixture |

A `friction-contact` certificate describes rigid bodies that touch each other, or the ground, on flat
patches: a ladder against a wall, a part in a fixture, an object in a robot hand, a stack of blocks,
an arch without mortar. Each patch pushes and does not pull, and its friction follows Coulomb's law:
the force along the surface is at most `μ` times the force along the normal. Schema:
[`schemas/friction-contact.schema.json`](../../schemas/friction-contact.schema.json); definitions:
`Englib/Mechanical/Contact/Friction.lean`, `Englib/Cert/Mechanical/Contact/Friction/Meaning.lean`.

| `claim` | Verdict | What it proves | Evidence |
|---|---|---|---|
| `"balance"` | `can-balance` | contact forces exist that balance every body, for every load in the range | the forces, for the corners of the range |
| `"no-balance"` | `cannot-balance` (bad news) | no contact forces balance the bodies: they cannot be at rest | a virtual motion |
| `"force-closure"` | `force-closure` | contact forces exist for every force and couple on one body | the forces for the unit loads |

## What the answers mean

**`cannot-balance` is final, within the model.** A body at rest is in balance. If no contact forces
balance the loads, the bodies are not at rest. This holds for the coefficients given and for all
smaller ones. The motion in the certificate is a proof, not a prediction: the bodies may start to
move in another way.

**`can-balance` says that the bodies can stay at rest. It does not say that they do.** Three reasons:

- *The forces between rigid bodies are not determined by statics.* A block of 100 N between two walls
  is held by friction if the walls squeeze it with 200 N at `μ = 0.25`. If they only touch it, it
  falls. Both obey every law of the model, and nothing in the data says which happens. The squeeze
  comes from how the block was put there and from the small deformations of the bodies. The example
  [`friction_wedged.py`](../../examples/python/friction_wedged.py) shows it.
- *Coulomb friction does not follow the rule on which the static theorem of plasticity rests*
  (associated flow): a contact that slides does not open, while that theorem would have it open at
  the slope `μ`. So forces in balance do not rule out sliding, as they rule out the collapse of a
  ductile frame in [`frame-collapse`](frame-collapse.md). There are rigid blocks that fail although
  forces in balance exist (see [Nanayakkara, Liew and Gilbert, 2025](https://doi.org/10.1016/j.ijsolstr.2025.113593),
  section 1, and the works cited there).
- *Rest can be unstable.* A small push may be enough to start a motion that does not stop.
  [Várkonyi and Or, 2016](https://arxiv.org/abs/1603.09672) study this for a body on two contacts:
  the equilibrium is unstable when a motion is also consistent with the same loads.

So use `can-balance` as a necessary condition. It says more when the forces that squeeze the bodies are
known by other means, such as a clamp of known force: give this force as a load, as the fixture example
does.
[Haas-Heger and Ciocarlie, 2020](https://arxiv.org/abs/1905.00134) explain the same point for robot
hands: force closure needs fingers that press as the load asks, and passive contacts may not.

**Masonry.** With stones that do not break and joints that do not slide, forces in balance are the
classical safe theorem: a line of thrust inside the arch shows that it stands. The certificate also
checks the friction at every joint. When joints may slide, the second point above applies: try the
same question with less friction (`friction_limits`). If the balance needs all the friction there is,
do not rely on it.

**The contact forces in the certificate are one possible set, not a prediction.** The block between two
walls balances with a squeeze of 200 N and with one of 2000 N. Do not read a safety margin from them.

## What is exact

- **The friction cone is the round one.** With a normal `N` of any length, a force `F` is in the cone
  when `F · N ≥ 0` and `|N|² |F|² ≤ (1 + μ²) (F · N)²`. This needs no square root and no unit
  vectors, so it is decided with fractions (`DryContact.coneQ_iff`). No polygon replaces the cone in
  the theorems. The Python search uses a pyramid of up to 256 edges in space; it can miss an answer
  very close to the limit, never give a wrong one.
- **Every load in the range.** The loads that can be balanced form a convex cone
  (`DryContact.canHold_sum`). The forces at the corners of the range therefore cover every average of
  the load cases (`Cert.VerifiedFrictionContact.canHold_polytope`), and every sum of them with factors
  that are not negative (`Cert.VerifiedFrictionContact.canHold`). A person on a ladder is covered by
  two cases, at the foot and at the top.
- **Uncertain friction.** What is balanced for `μ` is balanced for every greater coefficient at every
  contact (`DryContact.CanHold.mono`). Give the smallest coefficient for `"balance"` and
  `"force-closure"`, the greatest for `"no-balance"`.
- **Whole contact areas.** `"no-balance"` excludes any finite number of point forces anywhere on the
  patches, not only at the corners given. For `"balance"`, forces at the corners are enough: they
  can do what any others can (`DryContact.canHold_iff_corners`).
- **Limits of a load.** When a load factor can be balanced and a greater one cannot, no factor beyond
  it can (`DryContact.not_canHold_beyond`). Two certificates bracket the largest load, or the least
  friction (`friction_limits` in Python).

The balance is exact: forces and moments of every body add up to 0, not to a small number.

## The virtual motion

Give every body a small velocity. At a contact, let `v` be the velocity of one side relative to the
other. A force in the friction cone never does negative work on `v` when `v` opens the contact at
least `μ` times as fast as it slides. If this holds at every corner of every contact, the contact
forces together do no negative work, whatever they are. Bodies in balance receive no work at all from
all forces together. So if the loads do positive work on the motion, there is no balance
(`DryContact.not_canHold_of_escape`). For a round cone this is the exact dual test, also decided with
fractions.

## Fields

| Field | Meaning |
|---|---|
| `dim` | 2 (plane) or 3 (space); every point and vector has this many components |
| `bodies` | names; bodies are numbered from 0 |
| `contacts` | `name`, `body`, `other` (left out: the ground), `normal` (into `body`, any length above 0), `friction`, `points` (corners of the flat contact area; one for a point contact) |
| `cases` | `name`, `loads` (`body`, `point`, `force`, and `moment`: 1 number in the plane, 3 in space), and `forces` or `motion` |
| `forces` | per contact and per point, the force on the contact's `body`; its `other` side receives the opposite |
| `motion` | per body, the velocity of its point at the origin of the axes, then its rotation rate: `[u, w, θ]` in the plane, 6 numbers in space |
| `body`, `unitForces` | for `"force-closure"`: the body, and the forces for the unit loads, in the order of the schema |

Weights are loads like the others: do not forget them. A problem in the plane is the same problem in
space with all forces in the plane, so both use the same theorems.

## Not covered

Dynamics, impact and vibration; how the state was reached; the strength and the deformation of the
bodies; rolling and drilling resistance; adhesion (a contact that can pull); friction that differs
with direction; whether the coefficient is right. The friction coefficient is an input that
[tests](few-tests-validation.md) must support. A curved surface is given as several flat patches.
For how large the contact forces of a grasp must be, use load cases with the real loads: force
closure allows forces of any size.

## Messages

`contact "floor", point (3, 0): the force (-67.5, 100) needs a friction coefficient of about 0.676,
more than 0.67`; `the force … pulls; a contact can only push`; `body "ladder" is not in balance: a
force … and a moment … about the origin are left`; `the relative velocity … does not open the contact
at least 0.3 times as fast as it slides`; `the loads do no positive work on the motion`.

## Example

[`friction_ladder.py`](../../examples/python/friction_ladder.py) solves the ladder by hand and by
certificate (least friction 0.675); [`friction_fixture.py`](../../examples/python/friction_fixture.py)
holds a part under every cutting force in a box, and an object in a hand;
[`friction_arch.py`](../../examples/python/friction_arch.py) brackets the least thickness of a
semicircular arch next to the known value of 0.1075 times the radius
([Cocchetti and Rizzi, 2020](https://doi.org/10.1007/s10957-020-01772-0)).

```python
from englib_cert import Contact, check, friction_contact_certificate

cert = friction_contact_certificate(
    ["ladder"],
    [Contact("floor", "ladder", normal=(0, 1), friction=0.7, points=[(3, 0)]),
     Contact("wall", "ladder", normal=(1, 0), friction=0, points=[(0, 4)])],
    {"person at the top": [("ladder", (1.5, 2), (0, -200)), ("ladder", (0, 4), (0, -800))]})
print(check([cert])[0].verdict)      # can-balance
```
