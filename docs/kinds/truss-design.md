# Design certificates

| `kind` | Claim |
|---|---|
| `"truss-design"` | equilibrium, plus member strength and a named buckling law |

A `truss-design` certificate is an equilibrium certificate (all fields
above, with `"kind": "truss-design"`) plus:

| Field | Type | Meaning |
|---|---|---|
| `members` | one object per element, in element order | `area` `A`, `allowableStress` `σ_allow`, `yieldStress` `σ_y`, `youngModulus` `E`, `secondMoment` `I` (about the buckling axis), all rationals `> 0` |
| `strengthLaw` | `{"name": "allowable-stress", "version": 1}` | the strength law |
| `bucklingLaw` | `{"name", "version"}` | `euler` 1 or `johnson-parabola` 1 |
| `bucklingFactor` | rational `γ > 0` | safety factor on the buckling load |
| `effectiveLengthFactor` | rational `k > 0` | effective length `k ℓ` (`1` for pinned ends) |
| `piSqLower` | rational `c > 0` | used in place of `π²`; at most the square of `3.14159265358979323846` |

All are required: a certificate without a named law is rejected.

Schema: [`schemas/truss-design.schema.json`](../../schemas/truss-design.schema.json);
authoritative definitions: `Englib/Civil/Truss/Strength.lean`,
`Englib/Cert/Civil/Truss/Design.lean`.

**What is checked**, exactly over `ℚ`, after the equilibrium checks: for
every member with force density `q` and squared length `ℓ²`,

* strength: `q² ℓ² ≤ (A σ_allow)²`;
* buckling, if `q < 0`, with `T = k² ℓ²` and `N_y = A σ_y`:
  * `euler` 1: `γ² q² ℓ² T² ≤ (c E I)²`;
  * `johnson-parabola` 1: `N_y T ≤ 2 c E I` (range of the law) and
    `γ² q² ℓ² ≤ (N_y (1 − N_y T / (4 c E I)))²`.

**What it proves** (`Cert.VerifiedDesign.strength`, `.buckling`), over `ℝ`,
with the axial force `N = q · √ℓ²`:

* `|N| ≤ A σ_allow` for every member;
* for every member in compression, `|N|` is at most the capacity of the named
  law (`BucklingLaw.capacity`): `π² E I / (γ T)` for `euler` 1, and
  `N_y (1 − N_y T / (4 π² E I)) / γ` for `johnson-parabola` 1.

**Limits.** This compares forces with a formula. Whether the formula suits a
real member is an engineering decision: Euler's load overestimates short
members, and Johnson's formula is empirical. No law here is a design code.
Not covered: imperfections, local and lateral-torsional buckling, connections,
self-weight and bending, out-of-plane buckling, fatigue, dynamics. See
[DISCLAIMER.md](../../DISCLAIMER.md).

**Error messages**: those of equilibrium certificates, then
`strengthLaw: unknown law …`, `bucklingLaw: unknown law …`,
`members: expected m entries …`, `members[j].<field> must be > 0`,
`<parameter> must be > 0`,
`members[j]: strength check fails (axial force exceeds area × allowableStress)`,
`members[j]: buckling check fails (law <name> version <v>: above its capacity or outside its range)`,
`piSqLower is not a certified lower bound of π²`.

`examples/python/truss_design.py` produces certificates
(`design_certificate`) for a steel Warren truss and prints floating-point
utilisations for information.
