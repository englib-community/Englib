# Instrument lag certificates

| `kind` | Claim |
|---|---|
| `"instrument-lag"` | a first-order instrument reads within a tolerance of a steady value after a waiting time, and at every later time |

An `instrument-lag` certificate claims that a first-order instrument (a thermometer, a pressure
gauge with a damper) reads within a tolerance of a steady value after a waiting time, and at every
later time, whatever it read at the start within a given error
(`Englib.OtherEngineering.Instrument`): the error shrinks as `e^(−t/τ)`. The checker bounds the
exponential exactly. Units: one time unit for `τ` and `t`; the measured unit for the errors.

**What it does not prove**: a first-order instrument and a steady value; a changing value leaves a
lag error, and the time constant changes with flow and immersion.

Schema: [`schemas/instrument-lag.schema.json`](../../schemas/instrument-lag.schema.json);
authoritative definitions: `Englib/OtherEngineering/Instrument.lean`,
`Englib/Cert/OtherEngineering/InstrumentLag.lean`.
