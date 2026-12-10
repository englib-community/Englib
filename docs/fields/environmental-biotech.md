# Environmental biotechnology (4103)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `EnvironmentalBiotech.Chemostat` | chemostat with Monod kinetics | steady states; biomass survives **iff** `D < μ(S_in)` (**washout** criterion) |
| `EnvironmentalBiotech.Bioremediation` | cleaning soil with microbes | **the time found brings the pollution down to the target** |
| `EnvironmentalBiotech.Screening` | chance of finding an active compound | **more samples never lower the chance of a hit** |
| `EnvironmentalBiotech.PredatorPrey` | biological control: predator and pest balance | **at the balance point neither population changes** |
| `EnvironmentalBiotech.Detection` | limit of detection of a test | **a signal above the blank plus `k σ` means a concentration above the limit** |
| `EnvironmentalBiotech.LightDepth` | light for algae under water | **algae get enough light exactly down to the compensation depth** |
| `EnvironmentalBiotech.NanoDiffusion` | diffusion of nanoparticles (Stokes–Einstein) | **half the size, twice the diffusion** |
| `EnvironmentalBiotech.Compost` | C:N ratio of a compost mix | **a mix has C:N at most `r` exactly when `∑ mᵢ (cᵢ − r nᵢ) ≤ 0`** |
| `EnvironmentalBiotech.Lagoon` | treatment lagoon (one mixed tank) | **a lagoon meets the target `Cₜ` exactly when the detention time `τ ≥ (C₀ / Cₜ − 1) / k`** |
| `EnvironmentalBiotech.Biogas` | biogas from a digester | **a digester gives the energy `E` exactly when the volatile solids fed are at least `E / (B H)`** |
