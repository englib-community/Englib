# Fluid mechanics and thermal engineering (4012)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is the motor of a pump strong enough for its duty?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, pump_certificate

TESTS = [{"flow": F(1, 100), "speed": 1450}, {"flow": F(5, 100), "speed": 1450}]   # m³/s

def pump(motor=20000):
    return pump_certificate(shutoff=40, fall=5000, curve_error=F(1, 2), static=20, loss=8000,
                            pipe_error=F(1, 2), suction=9, suction_loss=500, required=3, margin=1,
                            weight=9810, efficiency=F(7, 10), motor=motor, tests=TESTS,
                            conditions={"speed": 1450})

good = pump()
bad = pump(motor=10000)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A pump (invented curve and test data) lifting water 20 m, with a 20 kW motor, is accepted; with a 10 kW motor it is refused, because the motor cannot deliver the power the pump needs. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `FluidThermal.Fluid.Drag` | air resistance | twice the speed: four times the drag, **eight times the power** |
| `FluidThermal.Fluid.Gas` | fast gas flow, shock waves | **choked at the speed of sound**; shocks slow the gas down |
| `FluidThermal.Fluid.LapseRate` | when the air is stable | **a lifted parcel of air falls back exactly when the air cools slower than the dry adiabatic rate** |
| `FluidThermal.Fluid.Microchannel` | flow in thin tubes and channels | **half the radius, sixteen times the resistance** |
| `FluidThermal.Fluid.Murray` | branching blood vessels (Murray) | **vessels that follow Murray's law all have the same wall shear stress** |
| `FluidThermal.Fluid.Osmosis` | osmotic pressure of a solution | osmotic pressure grows with concentration; **reverse osmosis needs more pressure than that** |
| `FluidThermal.Fluid.Pipe` | smooth, slow (laminar) flow in a round pipe; pipes in series and in parallel | **Hagen-Poiseuille flow**; friction factor `64 / Re` |
| `FluidThermal.Fluid.PowerLaw` | fluids like paint, blood or mud | **shear-thinning fluids get thinner when stirred faster** |
| `FluidThermal.Fluid.Pump` | a pump joined to its pipes: flow, suction, motor | **the flow lies in a checked bracket**, errors included; refused outside the tests |
| `FluidThermal.Fluid.Settling` | particles that sink | sinking speed; what a tank catches |
| `FluidThermal.Fluid.Turbulent` | fast flow in pipes, measured friction | bound of the head loss; **refused outside the tests** |
| `FluidThermal.Fluid.Venturi` | measuring flow with a venturi or an orifice | **four times the pressure difference, twice the flow** |
| `FluidThermal.Fluid.VortexShedding` | wind making chimneys and cables vibrate | **at the critical wind speed the vortices shed exactly at the natural frequency** |
| `FluidThermal.Heat.Conduction` | fins, insulation, radiation shields | **insulation can lose more heat on thin pipes** |
| `FluidThermal.Heat.HeatExchanger` | two streams, parallel or counterflow | logarithmic mean difference; **exact lower bound of the heat**; refused outside the tests |
| `FluidThermal.Heat.Radiation` | heat lost by radiation | **heat flows from hot to cold**: the net exchange is positive exactly when the body is hotter |
| `FluidThermal.Numerics.Upwind` | a stable step for flow simulations (CFL) | **with a Courant number between 0 and 1 the scheme creates no new highs or lows** |
