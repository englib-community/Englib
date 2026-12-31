# Aerospace engineering (4001)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is a light aircraft above its stall speed on approach?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, stall_certificate

good = stall_certificate(weight=10000, density=F(1225, 1000), area=16, lift_coefficient=F(16, 10), speed=30)
bad = stall_certificate(weight=10000, density=F(1225, 1000), area=16, lift_coefficient=F(16, 10), speed=24)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

10 kN of weight, a wing of 16 m², flaps down (lift coefficient 1.6), sea level. At 24 m/s the aircraft would stall. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

**With the range of its tests.** Numbers that were measured hold where they were
measured, so the certificate can carry the tests (`with_validity`), and the checker refuses a value
outside them ([what each kind validates](../validation.md)).

```python
from fractions import Fraction as F
from englib_cert import check, with_validity, stall_certificate

tests = [{"liftCoefficient": F(14, 10), "density": F(11, 10), "speed": 25},
         {"liftCoefficient": F(17, 10), "density": F(13, 10), "speed": 45}]

good = with_validity(stall_certificate(weight=10000, density=F(1225, 1000), area=16, lift_coefficient=F(16, 10), speed=30), tests)
bad = with_validity(stall_certificate(weight=10000, density=F(1225, 1000), area=16, lift_coefficient=F(16, 10), speed=60), tests)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

The lift coefficient was measured in tests at 25 to 45 m/s. An approach at 30 m/s is inside the range; 60 m/s is above the stall speed but beyond what the tests show.

| Module | Contents | Key proved results |
|---|---|---|
| `Aerospace.AirData` | airspeed from the pitot tube | **up high, the true airspeed is above the indicated one**; both give the same dynamic pressure |
| `Aerospace.EclipseBattery` | battery energy for an eclipse | **the battery carries the load exactly when it holds the energy needed** |
| `Aerospace.Flight` | rockets, orbits, level flight | **rocket equation**; orbit speed; least drag |
| `Aerospace.Glide` | gliding distance | **from height `h` with glide ratio `E` an aircraft reaches `d` exactly when `h ≥ d / E`** |
| `Aerospace.LightTie` | choosing the lightest material | **the material with the higher strength per weight gives the lighter part** |
| `Aerospace.Range` | how far an aircraft flies (Breguet) | **more fuel, more range**; the fuel needed for a given range |
| `Aerospace.RocketThrust` | thrust of a rocket engine | **lower ambient pressure, more thrust** |
| `Aerospace.Stagnation` | heating of very fast flight | **at Mach 5 the air stopped on the nose is six times hotter** (in kelvin) |
| `Aerospace.StallSpeed` | lift and stall speed | **the wing carries the weight exactly when `V² ≥ 2 W / (ρ S C_L)`** |
| `Aerospace.ThinWall` | twisting a closed thin-walled tube | **the shear stress is safe exactly when `T ≤ 2 A t τa`** |
| `Aerospace.Transfer` | changing orbit | speeds on the way |
| `Aerospace.TurnRadius` | radius of a level turn | **a higher load factor gives a tighter turn** |
| `Aerospace.WeightBalance` | weight and balance of a loaded aircraft | **if every item sits within the limits, so does the centre of gravity** |
