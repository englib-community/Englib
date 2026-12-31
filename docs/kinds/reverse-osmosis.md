# Reverse osmosis flux certificates

| `kind` | Claim |
|---|---|
| `"reverse-osmosis"` | a membrane gives at least a water flux at an applied pressure, and so at any higher pressure |

A `reverse-osmosis` certificate claims that a membrane gives at least a water flux at an applied
pressure, and so at any higher pressure (`Englib.FluidThermal.Fluid.Osmosis`): the osmotic pressure
is `i c R T` (van 't Hoff), and the flux `A (Δp − Δπ)`. The gas constant is the exact SI value
`Constants.molarGas`. Units: SI (m/(s·Pa) for the permeability, Pa, mol/m³, K, m/s).

**What it does not prove**: a dilute solution (van 't Hoff) with the concentration at the membrane
surface given, so polarisation must be included in it; fouling lowers the permeability over time.
The gas constant is an input.

**Inputs refused**: a negative `pressure`, `vantHoff`, `concentration` or `temperature`.

Schema: [`schemas/reverse-osmosis.schema.json`](../../schemas/reverse-osmosis.schema.json);
authoritative definitions: `Englib/FluidThermal/Fluid/Osmosis.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/FluidThermal/ReverseOsmosis.lean`.

<!-- validity -->
**Range of validity** (`reverse-osmosis`). The numbers `permeability`, `pressure`, `concentration`, `temperature` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
