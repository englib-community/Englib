# Passage time certificates

| `kind` | Claim |
|---|---|
| `"passage-time"` | a ship covers a distance within a time with a current along its track, and so at any higher speed |

A `passage-time` certificate claims that a ship covers a distance within a time with a steady
current along its track, and so at any higher speed (`Englib.Maritime.Passage`): the time is `d / (v
+ c)`; it arrives on time exactly when `v ≥ d / T − c`. Units: nautical miles, knots, hours (or any
consistent set); a current against the ship is negative.

**What it does not prove**: a steady current along the track, and the speed through the water held
the whole way; cross currents, leeway and weather lengthen the passage.

Schema: [`schemas/passage-time.schema.json`](../../schemas/passage-time.schema.json);
authoritative definitions: `Englib/Maritime/Passage.lean`,
`Englib/Cert/Maritime/PassageTime.lean`.
