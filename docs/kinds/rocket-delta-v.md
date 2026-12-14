# Rocket Δv certificates

| `kind` | Claim |
|---|---|
| `"rocket-delta-v"` | a rocket stage gains at least a speed while its mass falls from one value to another |

A `rocket-delta-v` certificate claims that a rocket stage with exhaust speed `u`, burning from the
mass `m₀` down to `m_f`, gains at least a speed `Δv` (`Englib.Aerospace.Flight`, rocket equation):
the gain is `u ln(m₀ / m_f)`. The checker bounds the exponential of `Δv / u` exactly. Units: one
speed unit for `u` and `Δv`; one mass unit for both masses.

**What it does not prove**: the ideal rocket equation: gravity and drag losses come off the gain,
and the exhaust speed is taken as constant. Staging, steering and engine performance are other
checks.

Schema: [`schemas/rocket-delta-v.schema.json`](../../schemas/rocket-delta-v.schema.json);
authoritative definitions: `Englib/Aerospace/Flight.lean`,
`Englib/Cert/Aerospace/RocketDeltaV.lean`.
