# Radiation loss certificates

| `kind` | Claim |
|---|---|
| `"radiation-loss"` | a hot surface loses at most a heat flow by radiation, and so at any lower surface temperature |

A `radiation-loss` certificate claims that a hot surface loses at most a given heat flow by
radiation to cooler surroundings, and so at any lower surface temperature
(`Englib.FluidThermal.Heat.Radiation`): the net loss is `ε σ A (T₁⁴ − T₂⁴)`, with the
Stefan–Boltzmann constant `Radiation.stefanBoltzmann` (CODATA 2018). Units: m², K, W.

**What it does not prove**: a grey surface that sees only large surroundings at one temperature;
convection and conduction are other heat losses. The emissivity is an input.

Schema: [`schemas/radiation-loss.schema.json`](../../schemas/radiation-loss.schema.json);
authoritative definitions: `Englib/FluidThermal/Heat/Radiation.lean`,
`Englib/Cert/FluidThermal/RadiationLoss.lean`.
