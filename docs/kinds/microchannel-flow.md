# Microchannel flow certificates

| `kind` | Claim |
|---|---|
| `"microchannel-flow"` | a pressure difference drives at least a flow through a round microchannel |

A `microchannel-flow` certificate claims that a pressure difference drives at least a flow through a
round microchannel (`Englib.FluidThermal.Fluid.Microchannel`): the resistance is `8 μ L / (π r⁴)`,
and the flow `Δp / R` is bounded here with an exact lower bound on π. Units: Pa, Pa·s, m, m³/s.

**What it does not prove**: steady laminar flow of a Newtonian liquid in a long round channel;
entrance losses and slip are not counted.

Schema: [`schemas/microchannel-flow.schema.json`](../../schemas/microchannel-flow.schema.json);
authoritative definitions: `Englib/Core/Elementary/Trig.lean`,
`Englib/Cert/FluidThermal/MicrochannelFlow.lean`.
