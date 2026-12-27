# Diving depth certificates

| `kind` | Claim |
|---|---|
| `"dive-depth"` | a pressure hull at a depth carries at most its allowable pressure, and so at any shallower depth |

A `dive-depth` certificate claims that a pressure hull at a depth carries at most an allowable
outside pressure, and so at any shallower depth (`Englib.Maritime.DiveDepth`): `ρ g d`. Units:
kg/m³, m/s², m, Pa.

**What it does not prove**: hydrostatic pressure only; the allowable pressure comes from the hull's
design and the rules used.

**Inputs refused**: a negative `depth`.

Schema: [`schemas/dive-depth.schema.json`](../../schemas/dive-depth.schema.json);
authoritative definitions: `Englib/Maritime/DiveDepth.lean`,
`Englib/Cert/Maritime/DiveDepth.lean`.
