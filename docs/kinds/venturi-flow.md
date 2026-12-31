# Flowmeter certificates

| `kind` | Claim |
|---|---|
| `"venturi-flow"` | a venturi or an orifice plate passes a flow between two values at a given pressure difference |

A constriction of area `A₂` (throat over pipe diameter `β`) in a fluid of density `ρ` creates a
pressure difference `Δp` for the flow `Q = Cd A₂ √(2 Δp / (ρ (1 − β⁴)))`
(`Englib.FluidThermal.Fluid.Venturi.flow`). The certificate claims that `Q` lies between
`minFlow` and `maxFlow`; the checker bounds the square root exactly. With the full-scale
pressure difference of the transmitter, it shows that the meter covers the largest flow of the
plant. Four times the pressure difference gives only twice the flow (`Venturi.flow_four`), which
is why these meters have a narrow range.

**What it does not prove**: the discharge coefficient `Cd`, which comes from calibration or from
the standard that applies to the device; incompressible flow (for a gas, keep the pressure
difference small or use the expansion factor of that standard); a fully developed flow ahead of
the meter.

Schema: [`schemas/venturi-flow.schema.json`](../../schemas/venturi-flow.schema.json);
authoritative definitions: `Englib/FluidThermal/Fluid/Venturi.lean`,
`Englib/Cert/FluidThermal/Fluid/Venturi.lean`.

<!-- validity -->
**Range of validity** (`venturi-flow`). The numbers `dischargeCoefficient`, `beta`, `pressureDifference` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
