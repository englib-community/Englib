# Heat exchanger certificates

| `kind` | Claim |
|---|---|
| `"heat-exchanger"` | enough heat passes between two streams, inside the range of the tests |

A `heat-exchanger` certificate gives `arrangement` (`"parallel"` or `"counter"`), `hotFlow` and
`coldFlow` (mass flow times heat capacity), `conductance` (dirt included), `hot` and `cold` (inlet
temperatures), `needed` (heat), `tests` and `conditions`. Schema:
[`schemas/heat-exchanger.schema.json`](../../schemas/heat-exchanger.schema.json); definitions:
`Englib/FluidThermal/Heat/HeatExchanger.lean`,
`Englib/Cert/FluidThermal/Heat/HeatExchanger.lean`.

**Range.** Flows and inlet temperatures are always compared with the tests.

**What it proves** (`VerifiedHeatExchanger.needed_le_heat`): at least `needed` heat passes, for
every conductance at least the stated one. The bound uses the geometric mean of the temperature
differences, so a need very close to the exact heat can be refused.
