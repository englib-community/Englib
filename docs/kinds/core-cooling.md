# Core cooling certificates

| `kind` | Claim |
|---|---|
| `"core-cooling"` | accident results respect the criteria of a country |

A `core-cooling` certificate gives `cladding` (°C), `oxidation` and `hydrogen`
(fractions), with `country` and `law`. Schema:
[`schemas/core-cooling.schema.json`](../../schemas/core-cooling.schema.json); definitions:
`Englib/Resources/Nuclear/CoreCooling.lean`,
`Englib/Cert/Resources/Nuclear/CoreCooling.lean`. Transcribed so far: `US`,
`10-cfr-50.46-v1` (a regulation), and `FR`, `technical-guidelines-2000-surge-line-v1` (a
guide, for one accident, whose limits are strict: 1200 °C is refused). Coolable geometry and long-term cooling remain evidence; the calculation
itself is not checked.
