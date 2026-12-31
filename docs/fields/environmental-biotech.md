# Environmental biotechnology (4103)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Does the feed of a digester give the energy that was promised?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import biogas_certificate, check

good = biogas_certificate(solids=1000, methane_yield=F(3, 10), heating_value=36, energy=10000)
bad = biogas_certificate(solids=900, methane_yield=F(3, 10), heating_value=36, energy=10000)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

1000 kg of solids a day give the 10 000 MJ that were promised; 900 kg do not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

**With the range of its tests.** Numbers that were measured hold where they were
measured, so the certificate can carry the tests (`with_validity`), and the checker refuses a value
outside them ([what each kind validates](../validation.md)).

```python
from fractions import Fraction as F
from englib_cert import check, with_validity, biogas_certificate

tests = [{"methaneYield": F(25, 100), "heatingValue": 35},
         {"methaneYield": F(35, 100), "heatingValue": 37}]

good = with_validity(biogas_certificate(solids=1000, methane_yield=F(3, 10), heating_value=36, energy=10000), tests)
bad = with_validity(biogas_certificate(solids=1000, methane_yield=F(3, 10), heating_value=40, energy=10000), tests)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

The methane yield and the heating value were measured on samples of the feed. A heating value of 36 is inside the range of the samples; 40 is higher than any of them.

| Module | Contents | Key proved results |
|---|---|---|
| `EnvironmentalBiotech.Biofilter` | residence time and loading of a biofilter | **the loading is the concentration over the residence time** |
| `EnvironmentalBiotech.Biogas` | biogas from a digester | **a digester gives the energy `E` exactly when the volatile solids fed are at least `E / (B H)`** |
| `EnvironmentalBiotech.Bioremediation` | cleaning soil with microbes | **the time found brings the pollution down to the target** |
| `EnvironmentalBiotech.Chemostat` | chemostat with Monod kinetics | steady states; biomass survives **iff** `D < μ(S_in)` (**washout** criterion) |
| `EnvironmentalBiotech.Compost` | C:N ratio of a compost mix | **a mix has C:N at most `r` exactly when `∑ mᵢ (cᵢ − r nᵢ) ≤ 0`** |
| `EnvironmentalBiotech.Detection` | limit of detection of a test | **a signal above the blank plus `k σ` means a concentration above the limit** |
| `EnvironmentalBiotech.Lagoon` | treatment lagoon (one mixed tank) | **a lagoon meets the target `Cₜ` exactly when the detention time `τ ≥ (C₀ / Cₜ − 1) / k`** |
| `EnvironmentalBiotech.Langmuir` | uptake of a biosorbent | **never more than the capacity; more at a higher concentration** |
| `EnvironmentalBiotech.LightDepth` | light for algae under water | **algae get enough light exactly down to the compensation depth** |
| `EnvironmentalBiotech.NanoDiffusion` | diffusion of nanoparticles (Stokes–Einstein) | **half the size, twice the diffusion** |
| `EnvironmentalBiotech.PredatorPrey` | biological control: predator and pest balance | **at the balance point neither population changes** |
| `EnvironmentalBiotech.Screening` | chance of finding an active compound | **more samples never lower the chance of a hit** |
| `EnvironmentalBiotech.SterileInsect` | share of fertile matings | **more sterile males, fewer fertile matings** |
| `EnvironmentalBiotech.Wetland` | outflow of a treatment wetland | **a larger wetland, a cleaner outflow** |
