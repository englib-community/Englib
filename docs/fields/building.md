# Building (3302)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Does a house keep warm with its heating, without damp walls?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, heat_loss_certificate

wall = (100, F(13, 100), F(1, 25), [(F(1, 5), 1), (F(1, 5), F(1, 25))])
roof = (80, F(1, 10), F(1, 25), [(F(3, 10), F(1, 25))])
window = (15, F(13, 100), F(1, 25), [(F(1, 50), F(1, 25))])

good = heat_loss_certificate([wall, roof, window], room=20, cold=-10, extra=60, heating=5000, dew=12)
bad = heat_loss_certificate([wall, roof, window], room=20, cold=-10, extra=60, heating=3000, dew=12)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

Walls, roof and windows made of layers (W, m, °C). A heating of 3000 W is too small on a day at -10 °C. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

**With the range of its tests.** Numbers that were measured hold where they were
measured, so the certificate can carry the tests (`with_validity`), and the checker refuses a value
outside them ([what each kind validates](../validation.md)).

```python
from fractions import Fraction as F
from englib_cert import check, with_validity, heat_loss_certificate

wall = (100, F(13, 100), F(1, 25), [(F(1, 5), 1), (F(1, 5), F(1, 25))])
roof = (80, F(1, 10), F(1, 25), [(F(3, 10), F(1, 25))])
window = (15, F(13, 100), F(1, 25), [(F(1, 50), F(1, 25))])
tests = [{"cold": -15, "dew": 8}, {"cold": -5, "dew": 14}]

good = with_validity(heat_loss_certificate([wall, roof, window], room=20, cold=-10, extra=60, heating=9000, dew=12), tests)
bad = with_validity(heat_loss_certificate([wall, roof, window], room=20, cold=-25, extra=60, heating=9000, dew=6), tests)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

The tests of the walls were done between -15 and -5 degrees outside. The design day of -10 is inside the range; -25 is colder than any test (the heating is enough and the walls stay dry, but they were never tested so cold).

| Module | Contents | Key proved results |
|---|---|---|
| `Building.Clash` | clash detection in building models (BIM) | **two boxes share a point exactly when they overlap on every axis** |
| `Building.CostIndex` | updating costs with a price index | **updating in two steps is the same as in one** |
| `Building.Crew` | duration of work for a crew | **twice the crew, half the time (when the work can be shared)** |
| `Building.EarnedValue` | cost of a project | **over budget exactly when…** |
| `Building.Egress` | width of exits | **exits let `P` people out exactly when `P w ≤ W`** |
| `Building.HeatLoss` | insulation and heating of buildings | **the heating suffices** whenever it is no colder than planned; warm surfaces |
| `Building.HotWater` | energy to heat water | **a more efficient heater uses less energy** |
| `Building.Lighting` | number of luminaires (lumen method) | **`⌈E A / (Φ U M)⌉` luminaires give at least the illuminance `E`** |
| `Building.ModelReferences` | references in building models (BIM) | **every reference holds** (storeys, hosts, supports); **every structural element has a load path to a foundation** |
| `Building.Quantities` | bill of quantities | **stays in the budget** |
| `Building.RainHarvest` | rainwater collected by a roof | **a larger roof collects more** |
| `Building.Reverberation` | echo time of a room | **twice the absorption, half the reverberation time** |
| `Building.SolarGain` | solar gain through a window | **shading never adds gain** |
| `Building.Ventilation` | ventilation rate of a room | **a fresh air flow meets both the air change and the per-person rate exactly when it meets each** |
