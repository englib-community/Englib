# Pump certificates

| `kind` | Claim |
|---|---|
| `"pump"` | flow, suction and motor of a pump, inside the range of the tests |

A `pump` certificate gives, in consistent units, the pump curve `shutoff - fall Q²`, the head
asked by the pipes `static + loss Q²`, their largest errors `curveError` and `pipeError`, the
suction side (`suction`, `suctionLoss`, `required`, `margin`), `weight` (of the fluid, per unit
volume), `efficiency`, `motor` (power), the bracket `lo`, `hi` of the flow, and `tests` and
`conditions` (lists of named parameters). Schema:
[`schemas/pump.schema.json`](../../schemas/pump.schema.json); definitions:
`Englib/FluidThermal/Fluid/Pump.lean`, `Englib/Cert/FluidThermal/Fluid/Pump.lean`.

**Range.** `lo` and `hi` are compared with the parameter `flow` of the tests. Every other
parameter of the tests (such as the speed) must be given as a condition.

**What it proves** (`VerifiedPump.flow_mem`, `power_le`, `Pump.suction_ok`): the flow lies between
`lo` and `hi`, the suction head is enough there, and the motor is strong enough. Evidence: the
head falls with the flow, the pipes ask for more with more flow, and the errors at the two ends.
