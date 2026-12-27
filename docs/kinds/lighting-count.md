# Lighting count certificates

| `kind` | Claim |
|---|---|
| `"lighting-count"` | a number of luminaires gives a room at least a mean illuminance, and so do more |

A `lighting-count` certificate claims that `N` luminaires give a room at least a mean illuminance,
and so do more (`Englib.Building.Lighting`, lumen method): the illuminance is `N Φ U M / A`. The
illuminance asked comes from the code or standard that applies, which the certificate carries.
Units: lm per luminaire, m², lux; the utilisation and maintenance factors are fractions.

**What it does not prove**: the lumen method gives a mean over the working plane: uniformity, glare
and daylight are other checks; the illuminance asked comes from the code or standard that applies.

**Inputs refused**: a negative `flux`, `utilisation` or `area`; `maintenance` outside 0 to 1 (write
90% as `0.9`).

Schema: [`schemas/lighting-count.schema.json`](../../schemas/lighting-count.schema.json);
authoritative definitions: `Englib/Building/Lighting.lean`,
`Englib/Cert/Building/LightingCount.lean`.
