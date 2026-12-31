# Flame temperature certificates

| `kind` | Claim |
|---|---|
| `"flame-temperature"` | the adiabatic flame temperature of a fuel burnt completely in air lies between two temperatures |

A fuel (`"CH4"`, `"H2"` or `"CO"`) burnt completely with `airRatio` times the air it needs
(`Englib.Chemical.Combustion.flue`), with no heat lost, heats its products until their enthalpy
equals that of the fuel and air that came in at `inletTemperature`. The enthalpies are those of
the NASA Glenn coefficients (`Englib.Core.Gas.Nasa`), which include the enthalpies of
formation, so the heat of the reaction is not a separate input. The checker bounds every
enthalpy exactly and proves the energy balance at both ends (`Flame.Bracket.below`, `above`):
the products at `low` hold less enthalpy than the reactants, and at `high` more. Since the
enthalpy of each gas grows with temperature, the flame temperature lies between.

**What it does not prove**: complete combustion with no dissociation (above about 2000 K real
flames are colder, because CO₂ and H₂O partly split); no heat lost (a real burner loses heat,
so its flame is colder still); air made of O₂ and N₂ only, with `nitrogenPerOxygen` moles of N₂
per mole of O₂ (about 3.76 for dry air with argon counted as nitrogen, a value to take from your
own data); constant pressure.

Schema: [`schemas/flame-temperature.schema.json`](../../schemas/flame-temperature.schema.json);
authoritative definitions: `Englib/Chemical/FlameTemperature.lean`,
`Englib/Cert/Chemical/FlameTemperature.lean`.

<!-- validity -->
**Range of validity** (`flame-temperature`). The numbers `airRatio`, `inletTemperature` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
