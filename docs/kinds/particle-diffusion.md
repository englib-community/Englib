# Nanoparticle diffusion certificates

| `kind` | Claim |
|---|---|
| `"particle-diffusion"` | a nanoparticle diffuses at least at a rate in a liquid, and so does any smaller one |

A `particle-diffusion` certificate claims that a nanoparticle (or a virus, or a protein) diffuses at
least at a given rate in a liquid, and so does any smaller one
(`Englib.EnvironmentalBiotech.NanoDiffusion`, Stokes–Einstein): `D = k_B T / (6 π η r)`. The checker
uses a rational upper bound of `π` and the exact SI value `Constants.boltzmann`. Units: SI (K, Pa·s,
m, m²/s).

**What it does not prove**: the Stokes–Einstein relation for a sphere much larger than the liquid
molecules, in a dilute suspension; the radius is the hydrodynamic one, with any coating. The
Boltzmann constant is an input.

Schema: [`schemas/particle-diffusion.schema.json`](../../schemas/particle-diffusion.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/NanoDiffusion.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/EnvironmentalBiotech/ParticleDiffusion.lean`.
