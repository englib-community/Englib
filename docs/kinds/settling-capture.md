# Settling tank capture certificates

| `kind` | Claim |
|---|---|
| `"settling-capture"` | a settling tank catches particles of a given size |

A `settling-capture` certificate claims that a settling tank catches particles of a given size: a
particle sinking at Stokes' speed `v = ρ g d² / (18 μ)` reaches the floor (depth `H`) before the
water carries it out (length `L`, speed `u`) exactly when `u H / L ≤ v`
(`Englib.FluidThermal.Fluid.Settling`). Units: SI (kg/m³ for the extra density, m/s², Pa·s, m, m/s).

**What it does not prove**: Stokes' law for small spheres (Reynolds number well below 1) in an ideal
tank with even flow; turbulence, short-circuiting, scour and flocculation change what is caught.

**Inputs refused**: a negative `depth`.

Schema: [`schemas/settling-capture.schema.json`](../../schemas/settling-capture.schema.json);
authoritative definitions: `Englib/FluidThermal/Fluid/Settling.lean`,
`Englib/Cert/FluidThermal/SettlingCapture.lean`.

<!-- validity -->
**Range of validity** (`settling-capture`). The numbers `diameter`, `viscosity`, `flowSpeed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
