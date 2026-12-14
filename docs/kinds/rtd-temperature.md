# Resistance thermometer certificates

| `kind` | Claim |
|---|---|
| `"rtd-temperature"` | a resistance thermometer reading a resistance is at least at a temperature, and so at any higher reading |

An `rtd-temperature` certificate claims that a resistance thermometer reading a resistance is at
least a temperature above its reference, and so at any higher resistance
(`Englib.OtherEngineering.Rtd`): `(R / R₀ − 1) / α`. Units: Ω, 1/K, K.

**What it does not prove**: the linear law; over wide ranges the standard curve of the sensor's
class applies.

Schema: [`schemas/rtd-temperature.schema.json`](../../schemas/rtd-temperature.schema.json);
authoritative definitions: `Englib/OtherEngineering/Rtd.lean`,
`Englib/Cert/OtherEngineering/RtdTemperature.lean`.
