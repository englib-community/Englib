# Chemical engineering (4004)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Chemical.BatteryPack` | cells in series and in parallel | **the energy depends only on the number of cells** |
| `Chemical.CarbonCapture` | carbon capture at a power plant | **capture lowers the emissions per useful MWh exactly when it captures a larger share than it costs in output** |
| `Chemical.Combustion` | burning a fuel in air | **every atom is accounted for**; oxygen is left over exactly when the air ratio is at least 1 |
| `Chemical.CostScaling` | cost of a bigger plant (six-tenths rule) | **twice the size costs less than twice as much** when the exponent is below 1 |
| `Chemical.Distillation` | distillation columns | **enough stages** |
| `Chemical.Equilibrium` | where a reaction stops | **bracket of every equilibrium** |
| `Chemical.FirstOrder` | how a process answers a step | **after one time constant, more than 63 % of the change**; never overshoots |
| `Chemical.FlameTemperature` | adiabatic flame temperature of methane, hydrogen or carbon monoxide in air | **exact bracket of the flame temperature by the energy balance** |
| `Chemical.Flash` | separating a mixture | **exactly one split**, in a checked bracket; Fenske |
| `Chemical.Food.ThermalProcessing` | D, z and F values of thermal processing (not a process approval) | decimal reductions add up to `F / D_ref`; an `n`-D process leaves at most `N₀ 10⁻ⁿ` |
| `Chemical.HotReactor` | reactors that heat up | one steady temperature when cooling grows faster; **runaway** when it does not |
| `Chemical.Mixing` | mixing streams | **a mix is never richer than its richest stream nor poorer than its poorest** |
| `Chemical.PackedBed` | flow through a bed of particles | pressure drop never falls when the flow rises |
| `Chemical.Reactor` | tanks and tubes, first order reaction | **a tube converts at least as much as tanks in a row** |
| `Chemical.Sludge` | activated sludge tanks | the waste flow sets the sludge age; twice the tank, half the load |
| `Chemical.Stoichiometry` | reactions: composition matrix, stoichiometric coefficients | **element balance** (decidable) ⇒ **conservation of mass** for any atomic masses; element amounts invariant along the extent of reaction |
| `Chemical.WaterTreatment` | treatment stages in series | overall removal between the best stage and the sum of stages; **log removal values add** |
