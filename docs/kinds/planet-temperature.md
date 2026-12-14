# Planet temperature certificates

| `kind` | Claim |
|---|---|
| `"planet-temperature"` | a planet or a surface in radiative balance is at most at a temperature, and so with any higher albedo |

A `planet-temperature` certificate claims that a planet (or a satellite, or a surface in the sun) in
radiative balance is at most at a given temperature, and so with any higher albedo
(`Englib.Environmental.PlanetBalance`): the sunlight absorbed `S (1 − a) / 4` equals the heat
radiated `ε σ T⁴`. The Stefan–Boltzmann constant `σ` is an input, with its source. Units: W/m²,
fractions, W/m²/K⁴, K.

**What it does not prove**: a sphere at one uniform temperature, with albedo and emissivity averaged
over it; an atmosphere, day and night and heat from inside are not modelled.

Schema: [`schemas/planet-temperature.schema.json`](../../schemas/planet-temperature.schema.json);
authoritative definitions: `Englib/Environmental/PlanetBalance.lean`,
`Englib/Cert/Environmental/PlanetTemperature.lean`.
