# Lift certificates

| `kind` | Claim |
|---|---|
| `"lifts"` | each crane lift is within the crane's load chart |

A crane's load chart, from its maker, gives the largest load it may lift at each radius. The
radius is the distance from the crane's centre to the hook. Between two listed radii, the usual
rule is to read the next larger listed radius, which gives the smaller capacity.

A `lifts` certificate gives `radiusUnit`, `loadUnit`, `cranes` (each with a `name` and a
`chart` of `radius` and `capacity` rows, by increasing radius) and `lifts` (each with a `name`,
its `crane`, the `radius` and the `load`). The load includes the hook block and the rigging.
`share` (optional, default 1) allows only part of the chart, such as 3/4 for a critical lift.

**What it proves** (`VerifiedLifts.within_chart`): every lift is within its crane's chart, read
at the next larger listed radius, times the share.

**What it does not prove**: that the chart fits the crane's set-up (counterweight, outriggers,
boom length), or that the ground holds the crane. Englib has no built-in cranes.

**Report.**
- A refusal names the lift, the numbers and two fixes: `"pump skid": 15 t at 9 m is more than
  the 13 t "crane A" may lift there, read at 10 m. Fix: bring it within 8 m of the crane, or use
  "crane B", which can`.
- A radius beyond the chart is refused too.
- A pass names the lift closest to its limit.

**Inputs refused**: a negative `radius` or `load` of a lift.

Schema: [`schemas/lifts.schema.json`](../../schemas/lifts.schema.json); definitions:
`Englib/Civil/Construction/Lifts.lean`, `Englib/Cert/Civil/Construction/Lifts.lean`.
