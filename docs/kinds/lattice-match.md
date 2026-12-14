# Lattice match certificates

| `kind` | Claim |
|---|---|
| `"lattice-match"` | an alloy of two compound semiconductors with a composition matches the lattice of the substrate within a tolerance |

A `lattice-match` certificate claims that an alloy of two compound semiconductors (`A₁₋ₓBₓ`) with a
composition `x` has a lattice constant within a tolerance of the substrate's
(`Englib.Materials.Vegard`, Vegard's law): the lattice constant is `(1 − x) a_A + x a_B`, between
those of the two ends. Units: one length unit (Å or nm) for the lattice constants and the tolerance;
`x` is a fraction.

**What it does not prove**: Vegard's law, a straight line between the two compounds; real alloys bow
away from it, and the lattice constants at the growth temperature differ from those at room
temperature. Critical thickness and strain relaxation are other checks.

Schema: [`schemas/lattice-match.schema.json`](../../schemas/lattice-match.schema.json);
authoritative definitions: `Englib/Materials/Vegard.lean`,
`Englib/Cert/Materials/LatticeMatch.lean`.
