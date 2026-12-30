# Other engineering (4099)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Can a belt carry the grain that is asked for?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, conveyor_certificate

good = conveyor_certificate(density=800, area=F(5, 100), speed=2, demand=75)
bad = conveyor_certificate(density=800, area=F(5, 100), speed=F(15, 10), demand=75)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

Grain of 800 kg/m³ on a belt with 0.05 m² of section. At 2 m/s it carries 80 kg/s, more than the 75 asked; at 1.5 m/s it carries 60. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `OtherEngineering.Calibration` | two-point calibration of a sensor | **a two-point calibration line passes through both points and keeps the order of readings** |
| `OtherEngineering.Chute` | acceleration of material on a chute | **it slides exactly when the friction is below the slope** |
| `OtherEngineering.Conveyor` | belt conveyor capacity | **a belt carries at least `Q` exactly when its speed is at least `Q / (ρ A)`** |
| `OtherEngineering.Drying` | grain drying mass balance | **drying from moisture `w₁` to `w₂` removes `m (w₁ − w₂) / (1 − w₂)` of water** |
| `OtherEngineering.FieldCapacity` | area a machine covers per hour | **faster, more area** |
| `OtherEngineering.Instrument` | slow instruments | error shrinks exponentially |
| `OtherEngineering.Irrigation` | how much water a crop needs | **the water applied plus the rain covers the crop** |
| `OtherEngineering.Packing` | porosity, void ratio and bulk density | **porosity and void ratio are two views of the same packing: `n = e / (1 + e)`** |
| `OtherEngineering.Rtd` | temperature from a resistance thermometer | **more resistance, a higher reading** |
| `OtherEngineering.Silo` | grain in a silo | **pressure has a limit** |
| `OtherEngineering.Similitude` | scale models (Froude similarity) | **the model speed found gives the same Froude number as the full-size flow** |
| `OtherEngineering.Sprayer` | sprayer application rate | **a sprayer applies at most `R` exactly when its flow is at most `R v w`** |
| `OtherEngineering.StrainGauge` | resistance change and strain of a gauge | **reading back the change gives the strain** |
| `OtherEngineering.Tractive` | engine power for a drawbar pull | **the engine gives at least the drawbar power** |
| `OtherEngineering.Wheatstone` | Wheatstone bridge | **the bridge reads zero exactly when `R₁ R₃ = R₂ R₄`** |
