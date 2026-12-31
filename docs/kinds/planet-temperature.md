# Planet temperature certificates

| `kind` | Claim |
|---|---|
| `"planet-temperature"` | a planet or a surface in radiative balance is at most at a temperature, and so with any higher albedo |

A `planet-temperature` certificate claims that a planet (or a satellite, or a surface in the sun) in
radiative balance is at most at a given temperature, and so with any higher albedo
(`Englib.Environmental.PlanetBalance`): the sunlight absorbed `S (1 − a) / 4` equals the heat
radiated `ε σ T⁴`, with the exact Stefan–Boltzmann constant `Constants.stefanBoltzmann`; the check
uses its lower bound. Units: W/m², fractions, K.

**What it does not prove**: a sphere at one uniform temperature, with albedo and emissivity averaged
over it; an atmosphere, day and night and heat from inside are not modelled.

**Inputs refused**: `albedo` or `emissivity` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/planet-temperature.schema.json`](../../schemas/planet-temperature.schema.json);
authoritative definitions: `Englib/Environmental/PlanetBalance.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/Environmental/PlanetTemperature.lean`.

<!-- validity -->
**Range of validity** (`planet-temperature`). The numbers `albedo`, `emissivity` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
