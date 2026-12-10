# Fluid mechanics and thermal engineering (4012)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `FluidThermal.Fluid.Pipe` | smooth, slow (laminar) flow in a round pipe; pipes in series and in parallel | **Hagen-Poiseuille flow**; friction factor `64 / Re` |
| `FluidThermal.Fluid.Turbulent` | fast flow in pipes, measured friction | bound of the head loss; **refused outside the tests** |
| `FluidThermal.Fluid.Pump` | a pump joined to its pipes: flow, suction, motor | **the flow lies in a checked bracket**, errors included; refused outside the tests |
| `FluidThermal.Heat.HeatExchanger` | two streams, parallel or counterflow | logarithmic mean difference; **exact lower bound of the heat**; refused outside the tests |
| `FluidThermal.Fluid.Gas` | fast gas flow, shock waves | **choked at the speed of sound**; shocks slow the gas down |
| `FluidThermal.Heat.Conduction` | fins, insulation, radiation shields | **insulation can lose more heat on thin pipes** |
| `FluidThermal.Fluid.Settling` | particles that sink | sinking speed; what a tank catches |
| `FluidThermal.Fluid.Drag` | air resistance | twice the speed: four times the drag, **eight times the power** |
| `FluidThermal.Fluid.PowerLaw` | fluids like paint, blood or mud | **shear-thinning fluids get thinner when stirred faster** |
| `FluidThermal.Fluid.Microchannel` | flow in thin tubes and channels | **half the radius, sixteen times the resistance** |
| `FluidThermal.Heat.Radiation` | heat lost by radiation | **heat flows from hot to cold**: the net exchange is positive exactly when the body is hotter |
| `FluidThermal.Fluid.Murray` | branching blood vessels (Murray) | **vessels that follow Murray's law all have the same wall shear stress** |
| `FluidThermal.Fluid.Osmosis` | osmotic pressure of a solution | osmotic pressure grows with concentration; **reverse osmosis needs more pressure than that** |
| `FluidThermal.Numerics.Upwind` | a stable step for flow simulations (CFL) | **with a Courant number between 0 and 1 the scheme creates no new highs or lows** |
| `FluidThermal.Fluid.Venturi` | measuring flow with a venturi or an orifice | **four times the pressure difference, twice the flow** |
| `FluidThermal.Fluid.VortexShedding` | wind making chimneys and cables vibrate | **at the critical wind speed the vortices shed exactly at the natural frequency** |
| `FluidThermal.Fluid.LapseRate` | when the air is stable | **a lifted parcel of air falls back exactly when the air cools slower than the dry adiabatic rate** |
