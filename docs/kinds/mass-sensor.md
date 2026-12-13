# Resonant mass sensor certificates

| `kind` | Claim |
|---|---|
| `"mass-sensor"` | the mass added on a resonator, read from its frequency before and after, is between two values |

A resonator of stiffness `k` vibrates at `ω² = k / m`; a mass added lowers it, and the mass is read
exactly from the two frequencies: `k / ω² − k / ω₀²` (`Englib.Nanotechnology.MassSensor.added_eq`).
The certificate gives the frequencies in Hz (`ω = 2 π f`); the checker bounds `π` from both
sides, so the check is exact.

**What it does not prove**: a spring and a mass, with the stiffness unchanged by the added mass;
the mass rigidly attached; temperature, damping and drift are not counted.

Schema: [`schemas/mass-sensor.schema.json`](../../schemas/mass-sensor.schema.json);
authoritative definitions: `Englib/Nanotechnology/MassSensor.lean`,
`Englib/Cert/Nanotechnology/MassSensor.lean`.
