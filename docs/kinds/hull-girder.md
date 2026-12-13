# Hull girder certificates

| `kind` | Claim |
|---|---|
| `"hull-girder"` | in every load case, the bending stress of a ship's hull stays at most the allowed stress |

The hull is a long beam: the still-water moment `Msw` and the wave moment `Mw` bend it, and the
deck and the bottom carry the stress `|Msw + Mw| / Z` (`Englib.Maritime.HullGirder`). The
certificate lists the load cases (signs distinguish hogging and sagging) and claims that every
stress is at most the allowed stress; the check is exact (`HullGirder.stress_le_iff`).

**What it does not prove**: the wave moments and the allowed stress come from the rules of a
classification society, which Englib does not transcribe; the certificate carries the values,
and whoever writes it must cite the rule, its edition and its clause. Buckling of the deck and
bottom panels, shear and torsion are other checks.

Schema: [`schemas/hull-girder.schema.json`](../../schemas/hull-girder.schema.json);
authoritative definitions: `Englib/Maritime/HullGirder.lean`,
`Englib/Cert/Maritime/HullGirder.lean`.
