# Doped semiconductor carrier certificates

| `kind` | Claim |
|---|---|
| `"carrier-density"` | every equilibrium of a doped semiconductor has at least a density of electrons |

A `carrier-density` certificate claims that a doped semiconductor has at least a density of
electrons (`Englib.Materials.Semiconductor`): with the net doping `N` and the intrinsic density `i`,
charge neutrality and mass action give `n = (N + √(N² + 4 i²)) / 2`, bounded here exactly. Units:
one density unit (cm⁻³ or m⁻³).

**What it does not prove**: full ionisation and non-degenerate statistics, with the intrinsic
density at the working temperature.

Schema: [`schemas/carrier-density.schema.json`](../../schemas/carrier-density.schema.json);
authoritative definitions: `Englib/Core/Elementary/Sqrt.lean`,
`Englib/Cert/Materials/CarrierDensity.lean`.
