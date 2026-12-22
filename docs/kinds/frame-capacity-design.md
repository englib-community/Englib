# Frame capacity design certificates

| `kind` | Claim |
|---|---|
| `"frame-capacity-design"` | in every state of a plane frame in equilibrium with its loads whose plastic hinges are within their overstrength, every protected part holds, each demand proved from equilibrium |

A `frame-capacity-design` certificate gives a plane frame (`coords`, `members` from `u` to `v`,
`supports` with their restrained directions, fixed `loads` at each node, and optional variable
load `patterns`, each times a factor whose size is not known in advance), the `fuses` (a hinge
moment at the `start` or `end` of a `member`, or the factor of a load `pattern`, with strengths
and an overstrength factor, as in `capacity-design`) and the protected `parts`. Each part gives
its `demand` as a quantity of the frame (member forces `fx`, `fy`, `ms`, `me`; a node's load plus
reaction in direction `dof`; a load factor), its expression in the fuses (`fuses`, in the order
of the fuses, each once, plus `other`), its strengths, and a `freeBody`: multipliers of the
moment balance of some members and of the three balances of some nodes (a virtual displacement
and rotation). Schema:
[`schemas/frame-capacity-design.schema.json`](../../schemas/frame-capacity-design.schema.json);
definitions: `Englib/Civil/Frame/CapacityDesign.lean`,
`Englib/Cert/Civil/Frame/CapacityDesign.lean`.

The checker adds up the equations times their multipliers (where there is no support, with the
fixed loads and the patterns), and verifies, quantity by quantity, that the result is the demand
minus its expression. **What it proves** (`VerifiedFrameCD.holds`): in every state of the frame
in equilibrium with the loads, for any load factors, each demand equals its expression in the
fuses, so whatever the stiffness of the members; and whenever the hinge moments and load factors
are within their overstrength, every protected part is within its strengths.

A free body exists only when the demand is fixed by the hinges and the loads: when the frame
stays statically indeterminate after the hinges, the demand depends on the stiffness and no
certificate can be made (the producer says so). Not checked: the frame model (plane, loads at
nodes, no span loads); the overstrength and resistance factors and the parts to protect, which
are the code's (cite issuer, edition and clause); that the overstrength covers the real
strength (evidence); and that the real frame forms the intended mechanism.
