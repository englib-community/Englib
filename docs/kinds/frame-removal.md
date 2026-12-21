# Frame removal (alternate load path) certificates

| `kind` | Claim |
|---|---|
| `"frame-removal"` | a plane frame stands without each listed member (a column lost in an accident), by the static theorem |

A `frame-removal` certificate gives the intact frame (`coords`, `supports`, `members` with
their `axial`, `shear` and `bending` strengths) and `scenarios`. A scenario names the members
`removed`, the `loads` and `reactions` of the nodes, and the `forces` of every member (`fx`,
`fy`, `ms`, `me` and a checked `bound` of the axial force, as in [`frame`](frame.md)); the
removed members must carry no force. Schema:
[`schemas/frame-removal.schema.json`](../../schemas/frame-removal.schema.json); definitions:
`Englib/Civil/Frame/Plastic.lean`, `Englib/Cert/Civil/Frame/Robust.lean`.

**What it proves** (`RemovalScenario.static`, from `Frame.static_without`): in every scenario,
every member and node of the damaged frame balances the scenario's loads, every remaining
member is within its strength everywhere, and so no mechanism of the rigid, perfectly plastic
frame without the removed members collapses under those loads.

Not checked: which members must be considered lost and the loads that go with their loss (the
accidental combination, a factor for a sudden removal), which come from a design code, cited;
that the list of scenarios is complete; ductility, joints, buckling, large deflections (a
damaged frame may carry loads by catenary action, which is not counted here, so the check is on
the safe side for it).
