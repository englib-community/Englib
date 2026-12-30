# Environmental engineering (4011)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Does the runoff of a site stay below the allowed flow?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, runoff_certificate

good = runoff_certificate(coefficient=[F(9, 10), F(85, 100), F(2, 10)], area=[300, 200, 500], limit=F(6, 10))
bad = runoff_certificate(coefficient=[F(9, 10), F(85, 100), F(2, 10)], area=[300, 200, 100], limit=F(6, 10))
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A roof, paving and lawn with their runoff coefficients. With 500 m² of lawn the runoff is within the limit; with 100 m² (less ground to soak it up) it is not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Environmental.AirQuality` | limit values of ambient air quality, jurisdiction as data; EU: Directive (EU) 2024/2881, Annex I, Tables 1 and 2 | compliance of a year of averages with every limit value on that pollutant and period |
| `Environmental.BoxModel` | steady concentration over a city | **a deeper mixed layer, cleaner air** |
| `Environmental.CancerRisk` | excess cancer risk from a chronic exposure | **a higher concentration, a higher risk** |
| `Environmental.CarbonNitrogen` | carbon to nitrogen ratio of a blend | **the blend lies between the two materials** |
| `Environmental.Combustion` | CO₂ from burning fuel | **burning `m` of fuel stays within an emission cap `E` exactly when `m ≤ E M_C / (c M_CO₂)`** |
| `Environmental.DrinkingWater` | parametric values of drinking water, jurisdiction as data; EU: Directive (EU) 2020/2184, Annex I, Part B (nitrate, nitrite, arsenic, antimony, benzene, lead) | compliance of a sample with every clause that applies; the combined nitrate and nitrite condition |
| `Environmental.EnergyPayback` | energy payback of a solar panel or a wind turbine | **the device returns more energy than it cost exactly when it lasts longer than its payback time** |
| `Environmental.HazardQuotient` | health risk of a contaminant | **the hazard quotient is at most 1 exactly below the computed safe concentration** |
| `Environmental.LakeBalance` | steady pollutant level in a lake | **faster decay, a cleaner lake** |
| `Environmental.Landfill` | how long a landfill lasts | **recycling more makes the landfill last longer** |
| `Environmental.LifeCycle` | life cycle, recycling | bound of all that is made |
| `Environmental.PlanetBalance` | temperature of a planet | **a brighter planet (higher albedo) is cooler** |
| `Environmental.Plume` | smoke from a chimney | **a taller stack gives less pollution on the ground**; twice the wind, half the concentration |
| `Environmental.Recycling` | recycling rate | **if every stream recycles at least a rate `t`, so does the whole** |
| `Environmental.River` | oxygen in rivers, noise | Streeter-Phelps; decibels add |
| `Environmental.Runoff` | composite runoff coefficient | **the area-weighted runoff coefficient lies between the smallest and the largest** |
