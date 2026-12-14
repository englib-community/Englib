# Receiver clock bias certificates

| `kind` | Claim |
|---|---|
| `"clock-bias"` | the clock error of a satellite receiver, from a pseudorange to a known distance, is at most a value |

A `clock-bias` certificate claims that the clock error of a satellite receiver is at most a value,
from a pseudorange to a satellite at a known distance (`Englib.Geomatic.Satellite`): the range read
is the true distance plus the clock error times the speed of light, so the error is `(ρ − d) / c`.
The speed of light is the exact SI value `Constants.speedOfLight`. Units: m, m, s.

**What it does not prove**: the reading is taken as corrected for the atmosphere and the satellite
clock, and the true distance as known from the positions of satellite and receiver. The speed of
light is an input, with its source.

Schema: [`schemas/clock-bias.schema.json`](../../schemas/clock-bias.schema.json);
authoritative definitions: `Englib/Geomatic/Satellite.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/Geomatic/ClockBias.lean`.
