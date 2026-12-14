# Wind turbine power plausibility certificates

| `kind` | Claim |
|---|---|
| `"betz-limit"` | a power claimed for a wind rotor is not above the Betz limit |

A `betz-limit` certificate claims that a power rating for a wind rotor is not above what an ideal
rotor can take (`Englib.Mechanical.Wind.Betz`): every ideal turbine of this area in this wind takes
at most `16/27 · ρ A v³ / 2`. Units: kg/m³, m², m/s, W.

**What it does not prove**: an ideal rotor in uniform wind; the check only refuses impossible claims
and does not certify the rating.

Schema: [`schemas/betz-limit.schema.json`](../../schemas/betz-limit.schema.json);
authoritative definitions: `Englib/Mechanical/Wind/Betz.lean`,
`Englib/Cert/Mechanical/BetzLimit.lean`.
