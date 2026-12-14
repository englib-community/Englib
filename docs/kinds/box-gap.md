# Quantum confinement gap certificates

| `kind` | Claim |
|---|---|
| `"box-gap"` | an electron confined in a box has at least a gap between two neighbouring levels, and so does any smaller box |

A `box-gap` certificate claims that an electron confined in a box (a quantum well, a quantum dot) of
size `L` has at least a given gap between two neighbouring levels, and so does any smaller box
(`Englib.Nanotechnology.Box`): level `n` has the energy `n² c / L²` with `c = h² / (8 m)`, so the
gap above level `n` is `(2n + 1) c / L²`. Units: one energy unit; `c` in energy times length
squared.

**What it does not prove**: an infinitely deep box with the effective mass of the material in the
constant; finite barriers lower the levels, and excitons and interfaces shift them.

Schema: [`schemas/box-gap.schema.json`](../../schemas/box-gap.schema.json);
authoritative definitions: `Englib/Nanotechnology/Box.lean`,
`Englib/Cert/Nanotechnology/BoxGap.lean`.
