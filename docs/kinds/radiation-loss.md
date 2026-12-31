# Radiation loss certificates

| `kind` | Claim |
|---|---|
| `"radiation-loss"` | a hot surface loses at most a heat flow by radiation, and so at any lower surface temperature |

A `radiation-loss` certificate claims that a hot surface loses at most a given heat flow by
radiation to cooler surroundings, and so at any lower surface temperature
(`Englib.FluidThermal.Heat.Radiation`): the net loss is `ε σ A (T₁⁴ − T₂⁴)`, with the exact
Stefan–Boltzmann constant `Constants.stefanBoltzmann`. The loss is linear in `σ`, so the checker
evaluates it at both rational bounds of `σ`. Units: m², K, W.

**What it does not prove**: a grey surface that sees only large surroundings at one temperature;
convection and conduction are other heat losses. The emissivity is an input.

**Inputs refused**: a negative `surroundings`.

Schema: [`schemas/radiation-loss.schema.json`](../../schemas/radiation-loss.schema.json);
authoritative definitions: `Englib/FluidThermal/Heat/Radiation.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/FluidThermal/RadiationLoss.lean`.

<!-- validity -->
**Range of validity** (`radiation-loss`). The numbers `emissivity`, `surface`, `surroundings` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
