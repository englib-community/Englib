# Maritime engineering (4015)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Can a ship leave a harbour with this draught in river water?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, draught_certificate

good = draught_certificate(draught=F(95, 10), density=1025, lowest_density=1000, max_draught=F(98, 10))
bad = draught_certificate(draught=F(95, 10), density=1025, lowest_density=1000, max_draught=F(97, 10))
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

9.5 m in sea water (1025 kg/m³) grows deeper in river water (1000 kg/m³): 9.74 m. A limit of 9.8 m is met, 9.7 m is not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Maritime.Deadweight` | deadweight and cargo capacity | **a cargo fits exactly when lightship + consumables + cargo ≤ displacement** |
| `Maritime.DiveDepth` | outside pressure at a depth | **deeper, more pressure** |
| `Maritime.Endurance` | distance on the fuel carried | **burning less goes farther** |
| `Maritime.Floating` | floating boxes | **a checked barge comes back** after a tilt |
| `Maritime.FreshWater` | draught in fresh and in sea water | **a ship sinks deeper when it sails from the sea into fresh water** |
| `Maritime.HullGirder` | bending of a ship hull | **the hull is safe exactly when still-water plus wave moment is within `σa Z`** |
| `Maritime.Mooring` | wind force on a moored ship | **a stronger wind pushes harder** |
| `Maritime.Passage` | passage time with a current | **a ship arrives on time exactly when its speed is at least `d / T − c`** |
| `Maritime.Propulsion` | engine power for a ship | **10 % more speed costs 33 % more power** |
| `Maritime.SlowSteaming` | fuel of a voyage with the cube law | **with fuel per hour `k V³`, a voyage uses `k V² d`: slower is cheaper** |
| `Maritime.Submersible` | ballast of submersibles and hovercraft cushions | **with the ballast `ρ V - m`, the craft hangs still under water** |
| `Maritime.Trim` | trim from moving weights | **the ship stays on even keel exactly when the moments `∑ wᵢ dᵢ` cancel** |
| `Maritime.Waves` | sea waves | energy at half the speed of the crests |
