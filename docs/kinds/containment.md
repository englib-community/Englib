# Containment certificates

| `kind` | Claim |
|---|---|
| `"containment"` | the pressure stays within the design one, inside the range of the tests |

A `containment` certificate gives, in SI units, `volume`, `airPressure` and `design`
(absolute), `airTemperature` and `temperature` (K), `steamConstant`, `steam` (kg), with `tests`
and `conditions` as above. Schema:
[`schemas/containment.schema.json`](../../schemas/containment.schema.json); definitions:
`Englib/Resources/Nuclear/Containment.lean`,
`Englib/Cert/Resources/Nuclear/Containment.lean`.

**Range.** `volume` and `steam` are always compared with the tests; the temperature only if the
tests record it, as a condition.

**What it proves** (`VerifiedContainment.real_le_design`): the real pressure is within the
design one, if evidence shows that in range the model does not underestimate it.

**Inputs refused**: a `steamConstant` that is not positive (the steam would add no pressure).
