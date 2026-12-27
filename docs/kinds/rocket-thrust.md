# Rocket thrust certificates

| `kind` | Claim |
|---|---|
| `"rocket-thrust"` | a rocket engine gives at least a thrust at an ambient pressure and at every lower one |

A `rocket-thrust` certificate claims that a rocket engine gives at least a thrust at an ambient
pressure, and so at every lower one, up to vacuum (`Englib.Aerospace.RocketThrust`): the thrust is
`ṁ vₑ + (pₑ − pₐ) Aₑ`. Units: kg/s, m/s, Pa, m², N.

**What it does not prove**: one-dimensional exhaust at the exit plane without flow separation;
exhaust speed and exit pressure from tests or the nozzle design.

**Inputs refused**: a negative `massFlow`, `exhaustSpeed`, `exitPressure` or `ambientPressure`.

Schema: [`schemas/rocket-thrust.schema.json`](../../schemas/rocket-thrust.schema.json);
authoritative definitions: `Englib/Aerospace/RocketThrust.lean`,
`Englib/Cert/Aerospace/RocketThrust.lean`.
