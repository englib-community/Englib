# Frame plastic collapse certificates

| `kind` | Claim |
|---|---|
| `"frame-collapse"` | a ductile plane frame carries a required factor of its loads, with its collapse factor bracketed |

A `frame-collapse` certificate has the fields of a [`frame`](frame.md) certificate, where
`loads` is a load pattern and the member forces and `reactions` balance `factor` times it, plus
`factor`, `required`, and `motion`, a collapse mechanism: the velocities (horizontal, vertical,
anticlockwise rotation) of every node, zero where a support restrains it. Schema:
[`schemas/frame-collapse.schema.json`](../../schemas/frame-collapse.schema.json); definitions:
`Englib/Civil/Frame/Plastic.lean`, `Englib/Cert/Civil/Frame/Collapse.lean`.

**What it proves**: the member forces pass every check of `frame` under `factor` times the
pattern, and `0 ≤ required ≤ factor`. By the static theorem (`Frame.static`, from the principle
of virtual work), no mechanism of the rigid, perfectly plastic frame takes more work from
`required` times the pattern than its members dissipate
(`VerifiedFrameCollapse.carries`): members yield in axial force and form hinges at their ends,
with `|N| / axial + |M| / bending ≤ 1`. That interaction is inside every convex yield set of a
section through the same axial and bending strengths (`Frame.mem_of_diamond`), so the claim
holds for those too (`Frame.static_of_yield`). The checker reports the factor of the mechanism
(`upper`, rounded up), and no state within the strengths carries more than `upper` times the
pattern (`VerifiedFrameCollapse.le_upper`).

To let a hinge form inside a member, put a node there. Not checked: ductility, the strengths
themselves, buckling, deflections, joints, second-order effects. Shear does no work in the
mechanisms.
