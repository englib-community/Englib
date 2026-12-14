# Measurement temperature error certificates

| `kind` | Claim |
|---|---|
| `"gauge-temperature"` | measuring a part away from the reference temperature reads within a tolerance of its length |

A `gauge-temperature` certificate claims that measuring a part away from the reference temperature
reads within a tolerance of its length at that temperature (`Englib.Manufacturing.Precision`): part
and scale expand with their own coefficients, and the reading is `L (1 + αp Δ) / (1 + αs Δ)`. Units:
mm, 1/K, K.

**What it does not prove**: part and scale at one uniform temperature, linear expansion; the
reference temperature comes from the standard that applies.

Schema: [`schemas/gauge-temperature.schema.json`](../../schemas/gauge-temperature.schema.json);
authoritative definitions: `Englib/Manufacturing/Precision.lean`,
`Englib/Cert/Manufacturing/GaugeTemperature.lean`.
