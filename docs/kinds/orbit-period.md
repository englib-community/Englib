# Orbit period certificates

| `kind` | Claim |
|---|---|
| `"orbit-period"` | a satellite on a circular orbit of a given radius goes round in at most a time |

An `orbit-period` certificate claims that a satellite on a circular orbit of radius `r` goes round
in at most a given time (`Englib.Communications.Orbit`): gravity holds it on the circle exactly when
`r³ = μ T² / (4π²)`. The checker uses a rational upper bound of `π`. Units: SI (m³/s², m, s), or any
consistent set.

**What it does not prove**: a circular orbit around one spherical planet, with no drag and no
flattening of the planet. The radius is measured from the centre of the planet.

Schema: [`schemas/orbit-period.schema.json`](../../schemas/orbit-period.schema.json);
authoritative definitions: `Englib/Communications/Orbit.lean`,
`Englib/Cert/Communications/OrbitPeriod.lean`.
