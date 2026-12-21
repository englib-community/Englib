# Frame capacity design (ductile before brittle) certificates

| `kind` | Claim |
|---|---|
| `"frame-ductile"` | every member of a plane frame yields in bending before its shear strength is reached, and listed joints have stronger columns than beams |

A `frame-ductile` certificate gives the frame (`coords`, `members` with their `axial`, `shear`
and `bending` strengths), an `overstrength` factor `γ`, and `joints`: a `node`, the indices of
its `columns` and `beams` (every member at the node, each listed once), and a `ratio` `ρ`.
Schema: [`schemas/frame-ductile.schema.json`](../../schemas/frame-ductile.schema.json);
definitions: `Englib/Civil/Frame/Ductile.lean`, `Englib/Cert/Civil/Frame/Robust.lean`.

**What it proves**: for every member, `2 γ bending ≤ shear × length`, so in every state of the
frame in equilibrium whose end moments are within `γ` times the bending strengths, every shear
force is within its strength (`VerifiedFrameDuctile.shear_le`): the member fails by bending,
slowly and visibly, before it can break in shear. At every joint, `ρ ∑ beams ≤ ∑ columns` in
bending strength, so in every state in equilibrium whose beam moments there are within `γ`
times their strengths, `ρ (|∑ column moments| − |applied moment|) ≤ γ ∑ column strengths`: the
columns use at most `γ / ρ` of their joint strength while the beams yield
(`VerifiedFrameDuctile.joint_columns`).

Not checked: `γ` and `ρ`, which come from a design code (cited) or tests; that the real
strengths are within `γ` of the nominal ones; the reduction of a column's bending strength by
its axial force (give the reduced strengths); joints, connections and local buckling. The
joint result bounds the columns together, not the column above and the one below separately.
