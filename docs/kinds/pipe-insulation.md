# Pipe insulation certificates

| `kind` | Claim |
|---|---|
| `"pipe-insulation"` | an insulated pipe loses at most a given heat per metre |

Heat leaves a pipe of outer radius `a` through insulation of conductivity `k` up to the radius
`r`, then reaches the air with the coefficient `h`: the loss per metre is
`2π ΔT / (ln(r / a) / k + 1 / (r h))` (`Englib.FluidThermal.Heat.Conduction.lossPerLength`),
with `ΔT` the temperature of the pipe wall above the air. The checker bounds `π` and the
logarithm exactly and accepts when the loss is at most `maxLoss`.

A thin pipe or wire is a trap: up to the critical radius `k / h`, more insulation loses more
heat (`Conduction.insulation_le`). When such a claim fails, the checker says so.

**What it does not prove**: steady state, constant conductivity, the same coefficient all around
(radiation from the surface must be counted in it); the pipe wall and the fluid inside are not
counted (giving the fluid temperature as the wall temperature overestimates the loss).

Schema: [`schemas/pipe-insulation.schema.json`](../../schemas/pipe-insulation.schema.json);
authoritative definitions: `Englib/FluidThermal/Heat/Conduction.lean`,
`Englib/Cert/FluidThermal/Heat/Insulation.lean`.

<!-- validity -->
**Range of validity** (`pipe-insulation`). The numbers `conductivity`, `outsideCoefficient`, `temperatureDifference` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
