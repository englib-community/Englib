# Mechanical engineering (4017)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Mechanical.Strength.PlaneStress` | stresses at a point | **Mohr's circle**, principal stress, von Mises independent of the axes |
| `Mechanical.Strength.Shaft` | torsion of round shafts | stresses balance the torque; largest at the surface |
| `Mechanical.Machine.Parts` | gears and bolts | **a joint stays closed exactly when** the preload suffices |
| `Mechanical.Thermal.Refrigeration` | refrigerators, heat pumps | **none beats Carnot** |
| `Mechanical.Thermal.Engine` | petrol engines, gas turbines | efficiency; **compression that gives the most work** |
| `Mechanical.Machine.Spring` | coil springs | **stress allowed and coils apart** |
| `Mechanical.Machine.Group` | groups of bolts and welds | **stresses balance the load** |
| `Mechanical.Machine.Bearing` | rolling bearings | life; one load that damages as much as many |
| `Mechanical.Wind.Betz` | ideal wind turbine | **at most 16/27 of the wind power** |
| `Mechanical.Pressure.ThinVessel` | thin cylinder under pressure | force balance; **thick vessels are refused** |
| `Mechanical.Statics.Wrench` | 3D wrench systems (force and moment at a point) | moment balance about **any** point from balance about the origin, with tolerance propagation |
| `Mechanical.Vibration.Linear` | `M ẍ + C ẋ + K x = 0` | **energy never increases** (dissipative damping), conserved without damping; **natural-frequency certificates** `ω² ≥ λ`, Rayleigh upper bounds (two-sided period bounds) |
| `Mechanical.Vibration.Decay` | first-order form `ż = A z` of a damped system | **exponential decay** of every free vibration at a certified rate `α` |
| `Mechanical.Vibration.Forced` | harmonic load `F cos Ωt` | exact **steady-state response** solves the equation of motion; **amplitude bounds** `\|xᵢ(t)\| ≤ Aᵢ` for all `t` |
| `Mechanical.Machine.Belt` | belts around a drum | **pull grows exponentially** |
| `Mechanical.MEMS` | electrostatic micro-actuators | **pull-in: no balance above `8 k g³ / (27 ε A)`**, which is reached at a third of the gap |
| `Mechanical.Acoustics` | adding noise levels in decibels | **two equal sources: +10 log₁₀ 2 dB**; doubling the distance: −20 log₁₀ 2 dB |
| `Mechanical.Asset` | overall equipment effectiveness | **OEE is good parts times ideal cycle over planned time** |
| `Mechanical.Numerics.Quadrature` | numerical integration | **Simpson's rule is exact for cubics**; the trapezoid rule errs by `c (b − a)³ / 6` |
| `Mechanical.Flywheel` | sizing a flywheel | **energy swing = I ωm² Cs**; the inertia found absorbs the swing asked |
