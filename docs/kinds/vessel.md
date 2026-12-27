# Vessel certificates

| `kind` | Claim |
|---|---|
| `"vessel"` | the wall of a thin tank or pipe is thick enough for its pressure |

A `vessel` certificate gives `pressure`, `radius` (mean), `thickness`, `ratio` (the thin-wall range: radius at least `ratio` thicknesses) and `allowable` (stress), in consistent units. Schema:
[`schemas/vessel.schema.json`](../../schemas/vessel.schema.json).

**What it proves**: the hoop and axial stresses are at most the allowable one. A wall too thick for the thin-wall formulas is refused.

**Inputs refused**: a `ratio` that is not positive.
