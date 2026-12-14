# Escape speed certificates

| `kind` | Claim |
|---|---|
| `"escape-speed"` | a body moving at a speed at a distance from a planet escapes it, and so from any greater distance |

An `escape-speed` certificate claims that a body moving at the speed `v` at the distance `r` from
the centre of a planet escapes it (`Englib.Aerospace.Flight`): its energy `v²/2 − μ/r` is not
negative exactly when `v² ≥ 2μ/r`, and the same speed escapes from any greater distance. Units: SI
(m³/s² for `μ`, m, m/s), or any consistent set.

**What it does not prove**: one spherical planet and nothing else: no drag, no other bodies, no
thrust.

Schema: [`schemas/escape-speed.schema.json`](../../schemas/escape-speed.schema.json);
authoritative definitions: `Englib/Aerospace/Flight.lean`,
`Englib/Cert/Aerospace/Escape.lean`.
