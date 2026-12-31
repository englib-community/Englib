# Mechanical engineering (4017)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is a coil spring strong enough, and does it fit?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, spring_certificate

def spring(wire):
    return spring_certificate(force=200, coil=30, wire=wire, turns=8, modulus=80000,
                              correction=F(6, 5), allowed=400, room=30)

good = spring(wire=4)
bad = spring(wire=3)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A coil of 30 mm under 200 N, wire of 4 mm (N, mm): the stress is allowed. With a wire of 3 mm it is not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

**With the range of its tests.** Numbers that were measured hold where they were
measured, so the certificate can carry the tests (`with_validity`), and the checker refuses a value
outside them ([what each kind validates](../validation.md)).

```python
from fractions import Fraction as F
from englib_cert import check, with_validity, spring_certificate

tests = [{"modulus": 78000, "correction": F(11, 10), "allowed": 350},
         {"modulus": 82000, "correction": F(13, 10), "allowed": 450}]

good = with_validity(spring_certificate(force=200, coil=30, wire=5, turns=8, modulus=80000, correction=F(6, 5), allowed=400, room=30), tests)
bad = with_validity(spring_certificate(force=200, coil=30, wire=5, turns=8, modulus=80000, correction=F(6, 5), allowed=600, room=30), tests)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

The shear modulus, the correction factor and the allowed stress come from tests of the wire. An allowed stress of 400 is inside their range; 600 is higher than any test.

| Module | Contents | Key proved results |
|---|---|---|
| `Mechanical.Acoustics` | adding noise levels in decibels | **two equal sources: +10 log₁₀ 2 dB**; doubling the distance: −20 log₁₀ 2 dB |
| `Mechanical.Asset` | overall equipment effectiveness | **OEE is good parts times ideal cycle over planned time** |
| `Mechanical.Contact.Friction` | rigid bodies in contact with dry friction, in the plane and in space | **contact forces exist for every load in a polytope and every greater friction coefficient**, or **no contact forces exist** (a virtual motion proves it); force closure |
| `Mechanical.Flywheel` | sizing a flywheel | **energy swing = I ωm² Cs**; the inertia found absorbs the swing asked |
| `Mechanical.Linkage` | planar mechanisms moved by a crank: four-bar linkages, slider-cranks, several loops | **the loops close for every angle of a full turn**, on one continuous branch without a singular position; distances and angles within limits all along |
| `Mechanical.Linkage.Force` | masses, loads and reactions of a planar mechanism at a constant speed of its crank | **pin forces and motor torque exist, are unique and stay within limits at every angle** and for every speed of a range |
| `Mechanical.Linkage.FourBar` | the four-bar linkage, with its lengths as real numbers | **Grashof's theorem** and **Freudenstein's equation**; which link turns, dead positions, the transmission angle |
| `Mechanical.Linkage.Path` | the path of a point of a mechanism, and where a quantity is extreme | **a point stays within a distance of a wanted path at every angle of the crank**, also with a place for each angle; an extreme value is reached within a range of angles |
| `Mechanical.Linkage.Speed` | velocities and accelerations of a planar mechanism, by the angle of its crank | **the motion of a mechanism is twice differentiable** where it is not singular, and its derivatives solve the velocity and acceleration equations |
| `Mechanical.MEMS` | electrostatic micro-actuators | **pull-in: no balance above `8 k g³ / (27 ε A)`**, which is reached at a third of the gap |
| `Mechanical.Machine.Bearing` | rolling bearings | life; one load that damages as much as many |
| `Mechanical.Machine.Belt` | belts around a drum | **pull grows exponentially** |
| `Mechanical.Machine.Fasteners` | metric threads M1–M64 and bolt classes 4.6–12.9 (catalogs) | **the stress area used is at most the true one** |
| `Mechanical.Machine.Fits` | hole and shaft fits (H7/g6, …), 0 to 120 mm (catalog) | **any pair made within limits has a gap in the computed range** |
| `Mechanical.Machine.Group` | groups of bolts and welds | **stresses balance the load** |
| `Mechanical.Machine.Parts` | gears and bolts | **a joint stays closed exactly when** the preload suffices |
| `Mechanical.Machine.Spring` | coil springs | **stress allowed and coils apart** |
| `Mechanical.Machine.Tools` | spanner and hex key sizes for M1–M64 (catalog); toolkits | **every fastener can be turned with a tool from the kit** |
| `Mechanical.NoiseExposure` | permissible noise exposure, country as data; US: 29 CFR 1910.95, Table G-16 | compliance of a day's exposure through the combined dose, read conservatively |
| `Mechanical.Numerics.Quadrature` | numerical integration | **Simpson's rule is exact for cubics**; the trapezoid rule errs by `c (b − a)³ / 6` |
| `Mechanical.Pressure.ThinVessel` | thin cylinder under pressure | force balance; **thick vessels are refused** |
| `Mechanical.Rotor.CriticalSpeed` | whirl of a rotor with gyroscopic discs, and its critical speeds | **no critical speed in a whole range of speeds**, or one in it, from the critical values of a fixed pair of matrices; forward and backward whirl apart |
| `Mechanical.Statics.Wrench` | 3D wrench systems (force and moment at a point) | moment balance about **any** point from balance about the origin, with tolerance propagation |
| `Mechanical.Strength.PlaneStress` | stresses at a point | **Mohr's circle**, principal stress, von Mises independent of the axes |
| `Mechanical.Strength.Shaft` | torsion of round shafts | stresses balance the torque; largest at the surface |
| `Mechanical.Strength.ShaftStress` | round shafts, solid or hollow, under bending, torsion and axial force | **the von Mises stress is within the allowed stress at every point of a section**, from an exact test with a lower bound of `π` |
| `Mechanical.Strength.StressField` | stresses of a finite element result against a strength criterion | **every point and every combination of load factors in ranges**, exact test, both ways |
| `Mechanical.Strength.StressField.Combination` | strength criteria for stresses in three dimensions | **convex, so the ends of the load factors' ranges decide**; exact tests, both ways |
| `Mechanical.Strength.StressField.Principal` | greatest normal and shear stress in three dimensions | **exact tests without square roots or eigenvalues** |
| `Mechanical.Thermal.Engine` | petrol engines, gas turbines | efficiency; **compression that gives the most work** |
| `Mechanical.Thermal.Rankine` | the steam (Rankine) cycle: pump, boiler, turbine with wet outlet, condenser | **net power and efficiency at least those asked**, with IAPWS-IF97 enthalpies; the second law in the turbine and the pump; the energy balance closes |
| `Mechanical.Thermal.Refrigeration` | refrigerators, heat pumps | **none beats Carnot** |
| `Mechanical.Vibration.Decay` | first-order form `ż = A z` of a damped system | **exponential decay** of every free vibration at a certified rate `α` |
| `Mechanical.Vibration.Forced` | harmonic load `F cos Ωt` | exact **steady-state response** solves the equation of motion; **amplitude bounds** `\|xᵢ(t)\| ≤ Aᵢ` for all `t` |
| `Mechanical.Vibration.Linear` | `M ẍ + C ẋ + K x = 0` | **energy never increases** (dissipative damping), conserved without damping; **natural-frequency certificates** `ω² ≥ λ`, Rayleigh upper bounds (two-sided period bounds) |
| `Mechanical.Vibration.Response` | harmonic response over a whole band of frequencies, with uncertain values | **amplitudes within limits for every frequency of a band**, not at samples only; the steady motion exists and is unique |
| `Mechanical.Wind.Betz` | ideal wind turbine | **at most 16/27 of the wind power** |
