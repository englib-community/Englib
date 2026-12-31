# Drag power certificates

| `kind` | Claim |
|---|---|
| `"drag-power"` | pushing a body through a fluid at a speed takes at most a power against drag, and so at any lower speed |

A `drag-power` certificate claims that pushing a body through air or water at a speed takes at most
a given power against drag, and so at any lower speed (`Englib.FluidThermal.Fluid.Drag`): the force
is `ρ C_d A v² / 2` and the power `ρ C_d A v³ / 2`. Units: kg/m³, m², m/s, W.

**What it does not prove**: a drag coefficient that stays the same over the speeds covered, in still
fluid. Rolling resistance, drivetrain losses and climbing are other loads.

Schema: [`schemas/drag-power.schema.json`](../../schemas/drag-power.schema.json);
authoritative definitions: `Englib/FluidThermal/Fluid/Drag.lean`,
`Englib/Cert/FluidThermal/DragPower.lean`.

<!-- validity -->
**Range of validity** (`drag-power`). The numbers `dragCoefficient`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
