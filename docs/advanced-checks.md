# Advanced checks

A simple check tests one formula with fixed numbers. The checks on this page answer harder questions: *every* value in a
range, *every* combination of loads, the *true* solution of an equation. They are general, so each serves many fields.

First find your question. Then see [an example from your field](#by-field), and read [the limits](#limits) of the check.
For the most usual of them, [daily usage](daily-usage.md) has one line of Python. The others are written as a certificate:
the example programs show how.

## Which check do I need?

**A formula or an equation**

| Your question | Check |
|---|---|
| Does a formula stay within a limit for *every* value of its inputs in their ranges? | [`robust`](kinds/robust.md), or `englib.proved` |
| An equation has no formula for its answer (a friction factor, a rate of return). Is my answer right? Is it the only one? | [`root`](kinds/root.md) |
| Several equations are solved together (pipes, a power grid). Is there exactly one solution near my program's answer? | [`equations`](kinds/equations.md) |
| Does the true solution of a differential equation stay near my simulation, and within limits? | [`trajectory`](kinds/trajectory.md) |

**A structure or a network**

| Your question | Check |
|---|---|
| Is the solver's answer to `K u = f` close to the exact one, and within limits? | [`linear-system`](kinds/linear-system.md); for a network of pipes, heat or current, [`potential-network`](kinds/potential-network.md) |
| Does it hold under *every* combination of its loads, not only those that somebody tried? | [`combinations`](kinds/combinations.md) |
| Is it stable up to a load factor? How far does it sway when it is a little crooked? | [`buckling`](kinds/buckling.md) |
| How much can a ductile frame carry before it falls? | [`plastic-collapse`](kinds/plastic-collapse.md) |
| Is every natural frequency away from a machine? | [`frequency-bands`](kinds/frequency-bands.md) |
| Where is each natural frequency, by its number? Does a mode shape match? | [`mode-frequencies`](kinds/mode-frequencies.md) |

**A finite element result**

| Your question | Check |
|---|---|
| How far is it from *every* exact solution, at every point of a bar? | [`bar-error`](kinds/bar-error.md) |
| The same for a plate: the energy of the error, and a range for one number, such as an average | [`plate-error`](kinds/plate-error.md), [`tri-error`](kinds/tri-error.md) |
| The same for a solid | [`brick-error`](kinds/brick-error.md) |

**A decision**

| Your question | Check |
|---|---|
| Is this plan (a mix, a schedule, a set of power plants) the cheapest? | [`lp-optimal`](kinds/lp-optimal.md) |
| Is the probability of a failure below a limit? | [`fault-tree`](kinds/fault-tree.md) |
| Does every check of a cited law or standard hold, for every input in range? The copy of the rule must be reviewed. | [`design-code`](kinds/design-code.md) |

The checker never trusts the program that made the numbers, and its rules are proved in Lean. Each check still needs
evidence that the model fits the real system: its answer lists what is needed. **A check never shows that a real structure
or device is safe.**

## By field

Every program has a case that passes and one that fails. (In `new_checks_by_field.py`, only three of the examples have a
failing case.) All data are invented. There are more, for other checks, in
[examples by problem](examples-by-problem.md).

| Field | Question | Check | Example |
|---|---|---|---|
| Aerospace | Is the approach speed above the stall speed for every weight and air density? | `robust` | [`robust_stall.py`](../examples/python/robust_stall.py) |
| Aerospace | Can an aircraft fly the route for every fuel burn and lift-to-drag ratio? | `robust` | [`robust_breguet.py`](../examples/python/robust_breguet.py) |
| Aerospace | Does a fuselage frame hold under every mix of pressure, manoeuvre and gust? | `combinations` | [`combinations_frame.py`](../examples/python/combinations_frame.py) |
| Aerospace | Where is a satellite on its orbit (Kepler equation)? | `root` | [`root_kepler.py`](../examples/python/root_kepler.py) |
| Aerospace | Does a banked turn stay within the load factor limit? | `robust` | [`robust_bank_turn.py`](../examples/python/robust_bank_turn.py) |
| Aerospace | Is loss of pitch control below 1 in 10 million per flight hour? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Automotive | Does a car stop in time for every speed, reaction and grip in their ranges? | `robust` | [`robust_braking.py`](../examples/python/robust_braking.py) |
| Automotive | Is a car safe from rolling over for every load height? | `robust` | [`robust_rollover.py`](../examples/python/robust_rollover.py) |
| Automotive | Does an electric car reach 300 km for every battery and consumption? | `robust` | [`robust_ev_range.py`](../examples/python/robust_ev_range.py) |
| Automotive | Does a piston stay inside its cylinder for every crank angle? | `robust` | [`robust_slider_crank.py`](../examples/python/robust_slider_crank.py) |
| Automotive | Is total loss of braking below 1 in 100,000 per year? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Biomedical | Does a drug infusion stay in the safe window for every patient clearance? | `robust` | [`robust_infusion.py`](../examples/python/robust_infusion.py) |
| Biomedical | Does a dialysis session reach its dose for every clearance and body water? | `robust` | [`robust_dialysis.py`](../examples/python/robust_dialysis.py) |
| Biomedical | Does a defibrillator deliver an energy within its window? | `robust` | [`robust_defibrillator.py`](../examples/python/robust_defibrillator.py) |
| Biomedical | Is a finite element oxygen level in tissue within 0.5 mmHg of the true one? | `bar-error` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Building | At what temperature does a sunlit roof settle, for every wind? | `root` | [`root_roof.py`](../examples/python/root_roof.py) |
| Building | Does a wall meet a U-value limit for every conductivity in its range? | `robust` | [`robust_uvalue.py`](../examples/python/robust_uvalue.py) |
| Building | Does a wall with a thermal bridge stay above the dew point inside? | `potential-network` | [`network_wall.py`](../examples/python/network_wall.py) |
| Building | Does a classroom stay below 1000 ppm of CO₂ for every air flow? | `robust` | [`robust_co2.py`](../examples/python/robust_co2.py) |
| Building | Does a heat pump heat a house on a cold day (power from a chart with two inputs)? | `robust` | [`robust_heat_pump.py`](../examples/python/robust_heat_pump.py) |
| Building | Is the pitch of a roof within its range for every rise and run? | `robust` | [`robust_roof_pitch.py`](../examples/python/robust_roof_pitch.py) |
| Building | Do two rooms stay above 15 °C for a night after the heating stops? | `trajectory` | [`trajectory_house.py`](../examples/python/trajectory_house.py) |
| Building | Does a floor keep its natural frequencies away from the pace of walking? | `frequency-bands` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Chemical | Is a reaction fast enough for every temperature and activation energy? | `robust` | [`robust_arrhenius.py`](../examples/python/robust_arrhenius.py) |
| Chemical | Does a stirred tank reactor reach its conversion for every rate and residence time? | `robust` | [`robust_reactor.py`](../examples/python/robust_reactor.py) |
| Chemical | Does a heat exchanger meet its duty for every temperature difference? | `robust` | [`robust_lmtd.py`](../examples/python/robust_lmtd.py) |
| Chemical | Is a finite element concentration in a catalyst slab within 0.02 of the true one? | `bar-error` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Nuclear | How wrong can a finite element neutron flux be (one-group diffusion, quarter model)? | `plate-error` | [`plate_error_diffusion.py`](../examples/python/plate_error_diffusion.py) |
| Nuclear | How wrong can a finite element neutron flux be in fuel next to a reflector (two materials)? In what range is the average flux in the fuel? | `plate-error` | [`plate_error_reflector.py`](../examples/python/plate_error_reflector.py) |
| Nuclear | In what range is the average neutron flux in fuel around a control-rod channel (a plate with a hole; symmetry lines meet the absorbing walls)? Is it close to the value without the rod? (No: about 16 % lower.) | `plate-error` | [`plate_rod_channel.py`](../examples/python/plate_rod_channel.py) |
| Nuclear | Is a 3D finite element neutron flux accurate enough? A fuel block with a reflector, two meshes: the coarse one is proved within about 37 % (in energy), the refined one within about 10 %; a claim of 10 % for the coarse one is refused. | `brick-error` | [`brick_source_block.py`](../examples/python/brick_source_block.py) |
| Mechanical | How wrong can the temperature field of a heated plate be (energy of the error)? | `plate-error` | [`plate_error_heat.py`](../examples/python/plate_error_heat.py) |
| Civil | In what range is the torsion constant `J` of a 100 x 100 x 10 mm steel angle (an L shape with a sharp inner corner)? Is the thin-wall estimate inside it? (No: it is about 2 % too high.) | `plate-error` | [`plate_torsion_angle.py`](../examples/python/plate_torsion_angle.py) |
| Civil | Is a finite element model of a twisted angle section (an L-shaped bar, legs 60 × 20 mm) accurate enough? On a mesh of triangles: the coarse mesh (160 triangles) is proved within about 43 % in energy, the fine one (640) within about 23 %; a claim of 20 % for the coarse one is refused. The stress grows without limit at the sharp inner corner; the proof allows it. | `tri-error` | [`tri_angle_torsion.py`](../examples/python/tri_angle_torsion.py) |
| Civil | Is each of the three natural frequencies of a frame within 1 % of the computed value? | `mode-frequencies` | [`mode_frequencies_frame.py`](../examples/python/mode_frequencies_frame.py) |
| Civil | Do the natural frequencies of a frame stay 10 % away from the speed of a fan on its roof? | `frequency-bands` | [`frequency_bands_frame.py`](../examples/python/frequency_bands_frame.py) |
| Civil | Does a two-span beam hold under every combination? | `combinations` | [`combinations.py`](../examples/python/combinations.py) |
| Civil | Is a two-link column stable under its load? | `buckling` | [`buckling.py`](../examples/python/buckling.py) |
| Civil | Is a three-link mast stable under its top load? | `buckling` | [`buckling_tower.py`](../examples/python/buckling_tower.py) |
| Civil | Does a three-bar hanger carry 1.5 times its load? | `plastic-collapse` | [`plastic_collapse.py`](../examples/python/plastic_collapse.py) |
| Civil | Does the water pressure under a dam stay below its limit? | `potential-network` | [`network_seepage.py`](../examples/python/network_seepage.py) |
| Civil | How far does a slightly crooked column sway under its load? | `buckling` | [`buckling_sway.py`](../examples/python/buckling_sway.py) |
| Civil | Does a crooked mast stay within its sway limit under a top load? | `buckling` | [`buckling_mast_sway.py`](../examples/python/buckling_mast_sway.py) |
| Civil | Where do the first three buckling loads of a column lie? | `buckling` | [`buckling_column_modes.py`](../examples/python/buckling_column_modes.py) |
| Civil | At what angle must a water jet leave the nozzle to reach a window? | `root` | [`root_jet_angle.py`](../examples/python/root_jet_angle.py) |
| Civil | Does a water tower stay within its sway limit while its tank drains? | `trajectory` | [`trajectory_tower.py`](../examples/python/trajectory_tower.py) |
| Civil | Is a finite element cable sag under drifted snow within 2 cm of the true one? | `bar-error` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Communications | Does a radio link receive enough power for every distance and gain? | `robust` | [`robust_link.py`](../examples/python/robust_link.py) |
| Communications | Can a channel carry the data rate for every noise level? | `robust` | [`robust_shannon.py`](../examples/python/robust_shannon.py) |
| Communications | Does enough light reach the end of a fibre for every loss? | `robust` | [`robust_fibre.py`](../examples/python/robust_fibre.py) |
| Communications | How much does light bend when it passes from water into glass? | `robust` | [`robust_refraction.py`](../examples/python/robust_refraction.py) |
| Communications | Is a radio site off air less than 5 times in 1,000 years? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Control | Does a control loop keep its steady error small for every plant gain? | `robust` | [`robust_servo.py`](../examples/python/robust_servo.py) |
| Control | Does a control loop overshoot less than 10 % for every damping? | `robust` | [`robust_overshoot.py`](../examples/python/robust_overshoot.py) |
| Control | Does a control loop settle within 2 s for every damping and speed? | `robust` | [`robust_settling.py`](../examples/python/robust_settling.py) |
| Control | Does a controlled pendulum have exactly one resting angle near each set point? | `equations` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Electrical | What is the voltage at a load fed by one line, for every load (and is it the normal one, not the collapsed one)? | `equations` | [`equations_power_flow.py`](../examples/python/equations_power_flow.py) |
| Electrical | Does a battery deliver no more power than a load can take, for every resistance? | `robust` | [`robust_split.py`](../examples/python/robust_split.py) |
| Electrical | Does a resistor ladder stay within its current ratings? | `potential-network` | [`potential_network.py`](../examples/python/potential_network.py) |
| Electrical | Is the voltage drop of a cable below 3 % for every current? | `robust` | [`robust_cable_drop.py`](../examples/python/robust_cable_drop.py) |
| Electrical | Does a strain-gauge amplifier stay within its output range when all seven parts vary? | `robust` | [`robust_bridge.py`](../examples/python/robust_bridge.py) |
| Electrical | Does a single-phase load draw a real power within its range? | `robust` | [`robust_power_factor.py`](../examples/python/robust_power_factor.py) |
| Electrical | Does a solar panel never give its inverter more power than it takes, at any voltage, light and heat? | `robust` | [`robust_solar_peak.py`](../examples/python/robust_solar_peak.py) |
| Electrical | Does a substation lose supply less than 3 times in 1,000 years? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Electronics | Does a voltage divider stay in the input range for every resistor tolerance? | `robust` | [`robust_divider.py`](../examples/python/robust_divider.py) |
| Electronics | Is a filter cut-off frequency within its band for every part tolerance? | `robust` | [`robust_rc_filter.py`](../examples/python/robust_rc_filter.py) |
| Electronics | Does an LED get the right current for every supply and diode voltage? | `robust` | [`robust_led.py`](../examples/python/robust_led.py) |
| Electronics | Does a circuit board keep its natural frequencies out of the fan's 40 to 60 Hz? | `frequency-bands` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Energy | Does a protection system with 2-out-of-3 voting fail to act less than once in 50,000 demands? | `fault-tree` | [`fault_tree_voting.py`](../examples/python/fault_tree_voting.py) |
| Energy | Is loss of cooling in a plant less likely than 1 in 1,000 per year? | `fault-tree` | [`fault_tree_cooling.py`](../examples/python/fault_tree_cooling.py) |
| Energy | Is a gas pipeline's pressure within the design pressure of 49 CFR 192.105 at every gas temperature? (needs review) | `design-code` | [`design_code_gas_pipe.py`](../examples/python/design_code_gas_pipe.py) |
| Engineering practice | Does a project finish within budget for every cost performance in range? | `robust` | [`robust_budget.py`](../examples/python/robust_budget.py) |
| Engineering practice | Is a feed mix the cheapest? | `lp-optimal` | [`lp_optimal.py`](../examples/python/lp_optimal.py) |
| Engineering practice | Does a task finish before its deadline for every estimate in range? | `robust` | [`robust_pert.py`](../examples/python/robust_pert.py) |
| Engineering practice | Is a delivery late with probability below 10 %? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Environmental | Is the noise of a machine low enough at the fence for every source level and distance? | `robust` | [`robust_noise.py`](../examples/python/robust_noise.py) |
| Environmental | Does a river stay below its limit downstream of a discharge for every flow? | `robust` | [`robust_discharge.py`](../examples/python/robust_discharge.py) |
| Environmental | Is the ground-level pollution below its limit for every weather? | `robust` | [`robust_plume.py`](../examples/python/robust_plume.py) |
| Environmental | Is a finite element pollutant level in a channel within 0.05 mg/L of the true one? | `bar-error` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Environmental biotechnology | Does an activated sludge plant keep its food-to-biomass ratio in range? | `robust` | [`robust_sludge.py`](../examples/python/robust_sludge.py) |
| Environmental biotechnology | Does a digester keep the sludge long enough for every inflow? | `robust` | [`robust_digester.py`](../examples/python/robust_digester.py) |
| Environmental biotechnology | Do bacteria grow faster than they are washed out, for every food level? | `robust` | [`robust_monod.py`](../examples/python/robust_monod.py) |
| Environmental biotechnology | Does a chemostat have exactly one working steady state for each dilution rate? | `equations` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Finance | Is the rate of return of a project right? | `root` | [`root_irr.py`](../examples/python/root_irr.py) |
| Finance | Is a project worth it for every rate and cash flow in their ranges? | `robust` | [`robust_npv.py`](../examples/python/robust_npv.py) |
| Finance | Is a mortgage payment affordable for every interest rate? | `robust` | [`robust_mortgage.py`](../examples/python/robust_mortgage.py) |
| Finance | Does an investment beat inflation by 1 % for every rate? | `robust` | [`robust_real_return.py`](../examples/python/robust_real_return.py) |
| Finance | Does each bond price give exactly one yield? | `equations` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Fluids and heat | Is the friction factor of a pipe right (Colebrook equation)? | `root` | [`root.py`](../examples/python/root.py) |
| Fluids and heat | Does an orifice pass enough water for every pressure and discharge coefficient? | `robust` | [`robust_orifice.py`](../examples/python/robust_orifice.py) |
| Fluids and heat | Does a pump give enough head over its duty range, read on the maker's smooth curve? | `robust` | [`robust_pump_curve.py`](../examples/python/robust_pump_curve.py) |
| Fluids and heat | What are the head and flows where three reservoirs meet, for every level and pipe roughness? | `equations` | [`equations_reservoirs.py`](../examples/python/equations_reservoirs.py) |
| Fluids and heat | Does a pump beat the pipes for every flow and speed, read on the maker's smooth chart? | `robust` | [`robust_pump_chart.py`](../examples/python/robust_pump_chart.py) |
| Fluids and heat | Does the pressure drop of a pipe stay below the pump head for every flow? | `robust` | [`robust_pipe.py`](../examples/python/robust_pipe.py) |
| Fluids and heat | Does an insulated pipe lose less than 500 W for every conductivity? | `robust` | [`robust_insulation.py`](../examples/python/robust_insulation.py) |
| Fluids and heat | Where does a pump work on its pipe system (pump curve from a table)? | `root` | [`root_pump_curve.py`](../examples/python/root_pump_curve.py) |
| Fluids and heat | Where does a fan settle on its duct, for any speed (a chart with one curve per speed)? | `root` | [`root_fan_chart.py`](../examples/python/root_fan_chart.py) |
| Fluids and heat | Does a draining tank keep enough water for one minute? | `trajectory` | [`trajectory_tank.py`](../examples/python/trajectory_tank.py) |
| Fluids and heat | Is a finite element temperature in a cooled pin within 0.2 °C of the true one? | `bar-error` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Geomatics | Is a surveyed parcel area within its tolerance for every measuring error? | `robust` | [`robust_parcel.py`](../examples/python/robust_parcel.py) |
| Geomatics | Is a horizontal distance within tolerance for every measuring error? | `robust` | [`robust_slope_distance.py`](../examples/python/robust_slope_distance.py) |
| Geomatics | Is a triangular parcel area within tolerance for every side error? | `robust` | [`robust_heron.py`](../examples/python/robust_heron.py) |
| Geomatics | Is a building height measured by angle within its tolerance? | `robust` | [`robust_survey_height.py`](../examples/python/robust_survey_height.py) |
| Geomatics | Is an angle found from three measured sides within its tolerance? | `robust` | [`robust_triangle_angle.py`](../examples/python/robust_triangle_angle.py) |
| Geomatics | Do two measured distances fix exactly one position in the box? | `equations` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Industrial biotechnology | Does a fermenter supply enough oxygen for every transfer rate? | `robust` | [`robust_fermenter.py`](../examples/python/robust_fermenter.py) |
| Industrial biotechnology | Does a sterilisation reach 12 log reductions for every temperature? | `robust` | [`robust_sterilize.py`](../examples/python/robust_sterilize.py) |
| Industrial biotechnology | At what food level do bacteria grow fast enough (Monod curve), for every growth constant? | `root` | [`root_monod.py`](../examples/python/root_monod.py) |
| Industrial biotechnology | Does a batch make enough product for every yield? | `robust` | [`robust_yield.py`](../examples/python/robust_yield.py) |
| Industrial biotechnology | Is a lost batch less likely than 1 in 100? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Manufacturing | Does an assembly keep its gap for every part within tolerance? | `robust` | [`robust_stackup.py`](../examples/python/robust_stackup.py) |
| Manufacturing | Does a lathe have enough power for every cutting condition? | `robust` | [`robust_cutting.py`](../examples/python/robust_cutting.py) |
| Manufacturing | Is a process capable for every mean and spread in range? | `robust` | [`robust_capability.py`](../examples/python/robust_capability.py) |
| Manufacturing | Does a machine-tool column keep its natural frequencies out of the spindle speeds? | `frequency-bands` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Maritime | Does a ship keep its stability margin for every loading? | `robust` | [`robust_ship.py`](../examples/python/robust_ship.py) |
| Maritime | Is the engine strong enough for every hull resistance and speed? | `robust` | [`robust_propulsion.py`](../examples/python/robust_propulsion.py) |
| Maritime | Do mooring lines hold a ship for every wind? | `robust` | [`robust_mooring.py`](../examples/python/robust_mooring.py) |
| Maritime | Does a ship keep enough righting arm for every heel? | `robust` | [`robust_righting_arm.py`](../examples/python/robust_righting_arm.py) |
| Maritime | Is loss of propulsion below 2 in 1,000 per year, with and without independent failures? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Materials | Is a cracked plate safe for every value of its uncertain inputs? | `robust` | [`robust.py`](../examples/python/robust.py) |
| Materials | Does a restrained bar stay below yield for every temperature rise? | `robust` | [`robust_thermal_stress.py`](../examples/python/robust_thermal_stress.py) |
| Materials | Is a fine-grained steel strong enough for every grain size? | `robust` | [`robust_hall_petch.py`](../examples/python/robust_hall_petch.py) |
| Materials | Does a steel tie still carry its load when it gets hot in a fire? | `robust` | [`robust_fire_steel.py`](../examples/python/robust_fire_steel.py) |
| Materials | Is a finite element hydrogen level in a steel wall within 0.01 of the true one? | `bar-error` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Mechanical | Is a finite element temperature in a heated rod within 0.5 °C of the true one everywhere? | `bar-error` | [`bar_error_heated_rod.py`](../examples/python/bar_error_heated_rod.py) |
| Mechanical | Is a shaft strong enough in torsion for every torque and diameter? | `robust` | [`robust_shaft.py`](../examples/python/robust_shaft.py) |
| Mechanical | Does a machine on springs stay clear of its running speed for every stiffness and mass? | `robust` | [`robust_frequency.py`](../examples/python/robust_frequency.py) |
| Mechanical | Does a machine stay within its vibration limit near resonance, for every speed and part? | `robust` | [`robust_resonance.py`](../examples/python/robust_resonance.py) |
| Mechanical | Does a shaft stay below yield for every bending and torsion stress? | `robust` | [`robust_vonmises.py`](../examples/python/robust_vonmises.py) |
| Mechanical | Is a floating-point answer close enough to the exact one? | `linear-system` | [`linear_system.py`](../examples/python/linear_system.py) |
| Mechanical | Does a crane reach the right distance for every boom angle? | `robust` | [`robust_crane.py`](../examples/python/robust_crane.py) |
| Mechanical | Does a damped spring stay within 12 cm while it swings? | `trajectory` | [`trajectory_spring.py`](../examples/python/trajectory_spring.py) |
| Mechanical | Does a car wheel stay within 6 cm of rest after a bump, with a worn damper? | `trajectory` | [`trajectory_suspension.py`](../examples/python/trajectory_suspension.py) |
| Mechanical | Does a machine on a rubber mount that stiffens stay within its travel? | `trajectory` | [`trajectory_stiff_mount.py`](../examples/python/trajectory_stiff_mount.py) |
| Nanotechnology | Does a film reach its thickness for every growth per cycle in its range? | `robust` | [`robust_ald.py`](../examples/python/robust_ald.py) |
| Nanotechnology | Is an AFM cantilever stiffness in spec for every thickness? | `robust` | [`robust_cantilever.py`](../examples/python/robust_cantilever.py) |
| Nanotechnology | Is the Debye length short enough for a sensor for every salt level? | `robust` | [`robust_debye.py`](../examples/python/robust_debye.py) |
| Nanotechnology | Does a MEMS sensor keep its natural frequencies out of 5 to 8 kHz? | `frequency-bands` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Nuclear | Has a radioactive source decayed enough for every half-life in its range? | `robust` | [`robust_decay.py`](../examples/python/robust_decay.py) |
| Nuclear | Is a shield thick enough for every source strength and attenuation? | `robust` | [`robust_shield.py`](../examples/python/robust_shield.py) |
| Nuclear | Can the cooling remove the decay heat one hour after shutdown? | `robust` | [`robust_decay_heat.py`](../examples/python/robust_decay_heat.py) |
| Nuclear | Does a spent-fuel pool stay below 60 °C for ten hours after its cooling stops? | `trajectory` | [`trajectory_pool.py`](../examples/python/trajectory_pool.py) |
| Nuclear | Is a finite element temperature in a fuel plate within 1 °C of the true one? | `bar-error` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Other engineering | Does a silo wall carry the grain pressure for every friction and density? | `robust` | [`robust_silo.py`](../examples/python/robust_silo.py) |
| Other engineering | Does a sprayer stay within the label rate for every flow and speed? | `robust` | [`robust_sprayer.py`](../examples/python/robust_sprayer.py) |
| Other engineering | Does a conveyor carry enough for every load area and speed? | `robust` | [`robust_belt.py`](../examples/python/robust_belt.py) |
| Other engineering | Does a lift trap its passengers less than once in 1,000 years? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |
| Resources | Does a mine deliver its contract for every grade and recovery? | `robust` | [`robust_ore.py`](../examples/python/robust_ore.py) |
| Resources | Is a rock slope stable for every friction and slope angle? | `robust` | [`robust_slope.py`](../examples/python/robust_slope.py) |
| Resources | Is an ore blend the cheapest that meets the tonnage and metal targets? | `lp-optimal` | [`lp_blend.py`](../examples/python/lp_blend.py) |
| Resources | Does a mine lose ventilation less than 5 times in 1,000 years? | `fault-tree` | [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py) |

Run one with `python3 examples/python/NAME.py`.

## Limits

**`robust`**

- It reads `+ − × ÷`, whole powers, square roots, `exp`, `log`, `sin`, `cos`, `atan`, `asin`, `π`, and tables of one or two
  inputs, read on straight lines or on smooth curves. In Python also `tan` and `acos`. Since release 0.9.5 also `min`,
  `max` and `abs`.
- When an input appears more than once in the formula, the first range that the checker finds can be too wide. It then
  looks at the slopes, and cuts the ranges of the inputs in half, again and again, up to 4096 pieces (`split` sets this).
  With slopes, each cut makes the excess about four times smaller.
- Where the formula only rises (or only falls) with an input, this input needs no cuts: its worst value is at an end.
- A peak inside the ranges (resonance, the best point of a solar panel) is found in seconds: for a positive formula, the
  checker also reads the slope of the logarithm, where products become sums.
- Two cases can still need many pieces: a highest or lowest point exactly at the end of a range, with a slope of exactly 0
  there; and parts that cancel each other in a way that the logarithm does not undo.
- A table is never read outside its points. Tables have no formula for their slope: checks that need one, such as `root`
  with `"unique": true`, use ranges of slopes, which can be wider.

**`root`**

- With `"unique": true` it proves that the solution is the only one *in the range*. For this, the slope must stay above 0,
  or below 0. The checker cuts the range into up to 4096 pieces (`split`) and looks at each. A solution that is only just
  unique (a slope very close to 0) can still be refused.

**`buckling`**

- It covers loads that keep their direction.
- Its second-order check is linear: it takes a crooked shape as an extra load. It ignores yielding, cracks, large rotations,
  and what happens after buckling.

**`plastic-collapse`**

- The members must be ductile: they yield and keep their strength. Buckling is not covered. This is the plastic theory
  itself, not a gap. For brittle members (cast iron, glass, unreinforced masonry in tension), check the elastic forces: with
  `linear-system` for the analysis, and `robust` or `combinations` for the strength.

**`trajectory`**

- When a system settles (cooling, draining, mixing), errors shrink by themselves. For systems that swing (springs, control
  loops), this needs other `coordinates`. The checker can find them itself (`findCoordinates`), and finds them again on the
  way when the system changes. Each change costs a little, so errors still grow slowly over many swings.
- For a system that does not settle (a swing without damping, growth), errors grow. Only short runs of it pass.
- Paths are cubic curves, and what each step misses is bounded on up to 16 pieces.
