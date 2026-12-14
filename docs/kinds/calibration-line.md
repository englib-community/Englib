# Two-point calibration certificates

| `kind` | Claim |
|---|---|
| `"calibration-line"` | a sensor calibrated at two points reports values within a range for every raw reading in a span |

A `calibration-line` certificate claims that a sensor calibrated at two points `(r₁, y₁)` and `(r₂,
y₂)` reports values within a range for every raw reading in a span
(`Englib.OtherEngineering.Calibration`): the line through the two points keeps the order of the
readings. Units: the raw unit for the readings (counts, mV) and the measured unit for the values.

**What it does not prove**: a linear sensor; the uncertainty of the calibration standards and of the
readings are other checks.

Schema: [`schemas/calibration-line.schema.json`](../../schemas/calibration-line.schema.json);
authoritative definitions: `Englib/OtherEngineering/Calibration.lean`,
`Englib/Cert/OtherEngineering/CalibrationLine.lean`.
