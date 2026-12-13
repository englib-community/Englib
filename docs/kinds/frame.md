# Frame certificates

| `kind` | Claim |
|---|---|
| `"frame"` | a plane frame is in equilibrium and its members are strong enough |

A `frame` certificate gives `coords` (two per node), `loads` and `reactions` (per node:
horizontal force, vertical force, anticlockwise moment), `supports` (`node` and three flags
`restrained`) and `members`. A member goes from node `u` to node `v`; `fx`, `fy` and `ms` are the
forces and moment acting on it at `u`, and `me` the moment at `v`. Its strengths are `axial`,
`shear` and `bending`; `bound` is a bound of its axial force, which is checked. Schema:
[`schemas/frame.schema.json`](../../schemas/frame.schema.json); definitions:
`Englib/Civil/Frame/Equilibrium.lean`, `Englib/Cert/Civil/Frame/Equilibrium.lean`.

**What it proves** (`VerifiedFrame.strength`): members and nodes are in exact equilibrium, and
everywhere in every member `|N| / axial + |M| / bending ≤ 1` and `|V| ≤ shear`. Not checked:
that the state is the elastic one, buckling, deflections, joints, second-order effects. For
ductile frames, the static theorem of plasticity is the evidence that links an equilibrium
within the strength to the real frame.
