# Space frame certificates

| `kind` | Claim |
|---|---|
| `"space-frame"` | a frame in three dimensions is in equilibrium (six components at every member and node) and every member is strong enough in its own axes (axial force, two shears, torque, two bending moments) |

A `space-frame` certificate gives `coords` (three per node), `loads` and `reactions` (per node:
force along x, y, z, then moment about x, y, z, right-handed), `supports` (`node` and six flags
`restrained`) and `members`. A member goes from node `u` to node `v`; `f` and `ms` are the force
and moment vectors acting on it at `u`, and `me` the moment at `v` (global axes; the force at `v`
is `−f`). `orient` is its second axis `e₂`, perpendicular to it (for an I-section, along the
web: then `e₂` is the weak axis); its third axis is `e₃ = d × e₂`, with `d` from `u` to `v`. Its
strengths are `axial`, `shear2`, `shear3`, `torsion`, `bending2` and `bending3` (about `e₂` and
`e₃`); `boundN`, `bound2` and `bound3` bound its axial force and its bending moments at both
ends, and are checked. Schema: [`schemas/space-frame.schema.json`](../../schemas/space-frame.schema.json);
definitions: `Englib/Civil/Frame/Space.lean`, `Englib/Cert/Civil/Frame/Space.lean`.

The axes are not of length one, so that everything stays exact: a component along `e` is
`v · e / |e|`, and the checker compares squares. Python's `space_frame_certificate` computes the
elastic state, or takes another program's member end forces (`forces=`), and makes every member
and node balance exactly before writing the certificate.

**What it proves** (`VerifiedSpaceFrame.strength`, `force`, `moment`): members and nodes are in
exact equilibrium (six components each); loads and reactions balance; and everywhere in every
member `|N| / axial + |M₂| / bending2 + |M₃| / bending3 ≤ 1`, `|V₂| ≤ shear2`, `|V₃| ≤ shear3`
and `|T| ≤ torsion`. Not checked: that the state is the elastic one, that the linear interaction
is safe for the section, buckling (of members, lateral-torsional, local), warping, deflections,
joints, second-order effects. For ductile frames, the static theorem of plasticity is the
evidence that links an equilibrium within the strength to the real frame.

**Messages** name the member and what fails, with a fix: `members[8]: the bending moment about
e3 at its start is up to about 17.049, but bound3 is 1. Fix: bound3 of at least 17.049`; a node
or member that does not balance is named with the direction and the difference.
