# Automotive engineering (4002)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Does a car stop before the obstacle?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import braking_certificate, check

good = braking_certificate(speed=14, reaction=F(3, 2), slowing=5, distance=45)
bad = braking_certificate(speed=28, reaction=F(3, 2), slowing=5, distance=45)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

14 m/s (about 50 km/h), a reaction time of 1.5 s, a slowing of 5 m/s² on a wet road, 45 m to the obstacle. At 28 m/s the same car does not stop in time. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

**With the range of its tests.** Numbers that were measured hold where they were
measured, so the certificate can carry the tests (`with_validity`), and the checker refuses a value
outside them ([what each kind validates](../validation.md)).

```python
from fractions import Fraction as F
from englib_cert import check, with_validity, braking_certificate

tests = [{"speed": 8, "slowing": 4, "reaction": 1},
         {"speed": 25, "slowing": 6, "reaction": 2}]

good = with_validity(braking_certificate(speed=14, reaction=F(3, 2), slowing=5, distance=45), tests)
bad = with_validity(braking_certificate(speed=28, reaction=F(3, 2), slowing=5, distance=150), tests)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

The friction, the speeds and the reaction times were measured in two tests. A car at 14 m/s is inside their range. At 28 m/s the stop would be short enough, but nobody measured the friction at that speed, so the certificate is refused.

| Module | Contents | Key proved results |
|---|---|---|
| `Automotive.Braking` | stopping a car | **stops in time** |
| `Automotive.ChargeTime` | time to charge a battery | **more power, less time** |
| `Automotive.Cornering` | cars in a curve | **slides before it tips** |
| `Automotive.CrashPulse` | mean deceleration over a crush distance | **more crush, a gentler pulse** |
| `Automotive.Electric` | range of an electric car | **faster, shorter range** |
| `Automotive.Following` | keeping a safe gap to the car ahead | **a gap of one reaction distance is enough** if you brake at least as hard |
| `Automotive.FuelUse` | engine efficiency and fuel use | **efficiency × consumption × heating value = 3600** |
| `Automotive.Gearing` | gears, road speed and tractive force | **tractive force × road speed = efficiency × engine power, in every gear** |
| `Automotive.Grade` | climbing a grade | **a vehicle climbs a grade `s` exactly when `s ≤ F / (m g) − f`** |
| `Automotive.Lightweight` | lightest material for a given stiffness | **for the same stiffness, the lighter part is the one with the smaller `ρ / E`** |
| `Automotive.Regen` | energy returned by regenerative braking | **never more than the kinetic energy released** |
| `Automotive.RoadLoad` | road load and power at the wheels | **road load and power at the wheels grow with speed** |
| `Automotive.Rollover` | lateral acceleration at which a vehicle starts to tip | **a wider track, a higher threshold** |
| `Automotive.Tyre` | tyre size and speedometer error | **bigger tyres than the original ones: the car goes faster than the speedometer shows** |
