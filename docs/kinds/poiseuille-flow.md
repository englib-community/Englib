# Laminar pipe flow certificates

| `kind` | Claim |
|---|---|
| `"poiseuille-flow"` | every laminar velocity profile in a round pipe with a pressure gradient carries at least a flow |

A `poiseuille-flow` certificate claims that a pressure gradient drives at least a flow through a
round pipe in laminar flow (`Englib.FluidThermal.Fluid.Pipe`): every velocity profile balancing
pressure and viscous stress, with no slip at the wall, carries `π G R⁴ / (8 μ)`. Units: Pa/m, Pa·s,
m, m³/s.

**What it does not prove**: laminar, fully developed flow of a Newtonian fluid with no slip; the
Reynolds number is another check.

Schema: [`schemas/poiseuille-flow.schema.json`](../../schemas/poiseuille-flow.schema.json);
authoritative definitions: `Englib/Core/Elementary/Trig.lean`,
`Englib/Cert/FluidThermal/PoiseuilleFlow.lean`.
