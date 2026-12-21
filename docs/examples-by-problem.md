# Examples by problem

Each line is a question that one example answers. Each example has a case that is
proved and a case that is refused, and says why. Run one with
`python3 examples/python/<name>.py`; most take a few seconds. The data are invented
but typical.

Most examples write a certificate and check it. Those named `robust_…` check a
formula for every input in a range; `root_…` check a solution of an equation;
`trajectory_…` check a simulation over time. The [daily usage guide](daily-usage.md)
shows how to do the same for your own calculations.

Topics: [Start here](#start-here) · [Beams, columns, frames and trusses](#beams-columns-frames-and-trusses) · [Foundations, soil and slopes](#foundations-soil-and-slopes) · [Pipes, pumps, tanks and water](#pipes-pumps-tanks-and-water) · [Heating, buildings and comfort](#heating-buildings-and-comfort) · [Steam, turbines and heat exchangers](#steam-turbines-and-heat-exchangers) · [Machines and mechanical parts](#machines-and-mechanical-parts) · [Vibration](#vibration) · [Electrical power and wiring](#electrical-power-and-wiring) · [Electronics](#electronics) · [Logic circuits](#logic-circuits) · [Control](#control) · [Cars](#cars) · [Aircraft and satellites](#aircraft-and-satellites) · [Ships](#ships) · [Chemical and food processes](#chemical-and-food-processes) · [Biotechnology and health](#biotechnology-and-health) · [Environment and waste](#environment-and-waste) · [Nuclear and radiation](#nuclear-and-radiation) · [Reliability, risk and quality](#reliability-risk-and-quality) · [Surveying and drawings](#surveying-and-drawings) · [Materials, light and thin films](#materials-light-and-thin-films) · [Communications](#communications) · [Money, projects and planning](#money-projects-and-planning) · [How wrong can a computer model be?](#how-wrong-can-a-computer-model-be) · [Several fields at once](#several-fields-at-once)

## Start here

- Everyday checks in a few lines each: a beam, a column, a pipe, a frame, a tank, power plants [`daily_usage.py`](../examples/python/daily_usage.py)
- Is a Warren truss in balance? From a solver to a checked certificate, in Python, C++, Fortran, Java, Rust and TypeScript [`warren_truss.py`](../examples/python/warren_truss.py)

## Beams, columns, frames and trusses

- Are these beams and plane frames in balance and strong enough? [`beam_frame.py`](../examples/python/beam_frame.py)
- Is a two-link column stable under its load? [`buckling.py`](../examples/python/buckling.py)
- Where do the first three buckling loads of a column lie? [`buckling_column_modes.py`](../examples/python/buckling_column_modes.py)
- Does a crooked mast stay within its sway limit under a top load? [`buckling_mast_sway.py`](../examples/python/buckling_mast_sway.py)
- How far does a slightly crooked column sway under its load? [`buckling_sway.py`](../examples/python/buckling_sway.py)
- Is a three-link mast stable under its top load? [`buckling_tower.py`](../examples/python/buckling_tower.py)
- Is the cable of a small suspension bridge strong enough? [`cable.py`](../examples/python/cable.py)
- Does every part carry its load? [`capacity.py`](../examples/python/capacity.py)
- Does a two-span beam hold under every combination? [`combinations.py`](../examples/python/combinations.py)
- Is a reinforced concrete section strong enough in bending? [`concrete_section.py`](../examples/python/concrete_section.py)
- Do the loads and reactions of a 3D frame balance? [`equilibrium.py`](../examples/python/equilibrium.py)
- Is a design rule written as a table of cases well formed? [`formula_cases.py`](../examples/python/formula_cases.py)
- Does a portal frame carry 1.5 times its wind and floor loads, as a ductile frame? [`frame_collapse.py`](../examples/python/frame_collapse.py)
- Does a building frame stay up if a column is lost, and does it yield before it breaks? [`frame_robust.py`](../examples/python/frame_robust.py)
- A fan on the roof of a three-storey frame: do the frame's natural frequencies stay away from the fan's speed, with a 10 % margin? [`frequency_bands_frame.py`](../examples/python/frequency_bands_frame.py)
- Do the joists of a timber floor bend too much? [`joists.py`](../examples/python/joists.py)
- How large can the base shear and the torsion of a building get, from its modes? [`modal_combination.py`](../examples/python/modal_combination.py)
- Where is each natural frequency of a three-storey frame, and what does each mode look like? [`mode_frequencies_frame.py`](../examples/python/mode_frequencies_frame.py)
- Does a three-bar hanger carry 1.5 times its load? [`plastic_collapse.py`](../examples/python/plastic_collapse.py)
- What is the torsion constant of a steel angle, within a guaranteed range? [`plate_torsion_angle.py`](../examples/python/plate_torsion_angle.py)
- What are the area, centroid and second moments of these cross-sections, exactly? [`polygon_section.py`](../examples/python/polygon_section.py)
- Which axial forces and moments does a reinforced concrete column section give at its limits? [`rc_interaction.py`](../examples/python/rc_interaction.py)
- Does a steel tie still carry its load when it gets hot in a fire? [`robust_fire_steel.py`](../examples/python/robust_fire_steel.py)
- How much margin does a beam have, and which input matters most? [`robust_margins_beam.py`](../examples/python/robust_margins_beam.py)
- Does a silo wall carry the grain pressure for every friction and density? [`robust_silo.py`](../examples/python/robust_silo.py)
- Does a restrained bar stay below yield for every temperature rise? [`robust_thermal_stress.py`](../examples/python/robust_thermal_stress.py)
- Is a two-storey frame in three dimensions in balance, and is every member strong enough? [`space_frame.py`](../examples/python/space_frame.py)
- How far does a building move when it is pushed sideways? [`storeys.py`](../examples/python/storeys.py)
- Does a water tower stay within its sway limit while its tank drains? [`trajectory_tower.py`](../examples/python/trajectory_tower.py)
- Is a truss design in balance, with every member strong enough and safe from buckling? [`truss_design.py`](../examples/python/truss_design.py)
- Can a truss carry every load, or is it a mechanism? [`truss_stability.py`](../examples/python/truss_stability.py)
- Is the wall of a tank thick enough? [`vessel.py`](../examples/python/vessel.py)

## Foundations, soil and slopes

- Can the ground carry a footing, and how far does it sink? [`footing.py`](../examples/python/footing.py)
- Does the water pressure under a dam stay below its limit? [`network_seepage.py`](../examples/python/network_seepage.py)
- Does a garden retaining wall hold? [`retaining_wall.py`](../examples/python/retaining_wall.py)
- Is a rock slope stable for every friction and slope angle? [`robust_slope.py`](../examples/python/robust_slope.py)

## Pipes, pumps, tanks and water

- Is the air stable, how much flows through my channel or pipe, is my time step small enough? [`channel_checks.py`](../examples/python/channel_checks.py)
- A steel gas pipeline in the United States: is its pressure within the design pressure of 49 CFR 192.105, for every gas temperature in its range? [`design_code_gas_pipe.py`](../examples/python/design_code_gas_pipe.py)
- Three reservoirs joined at one junction: what is the head at the junction, and the flow in each pipe? [`equations_reservoirs.py`](../examples/python/equations_reservoirs.py)
- Does this P&ID balance, and does every vessel have a relief path? [`flow_network_plant.py`](../examples/python/flow_network_plant.py)
- Will the wind shake my chimney, how much heat does my pipe lose, does my flowmeter cover the flow? [`fluid_heat_checks.py`](../examples/python/fluid_heat_checks.py)
- How much heat does my tank radiate, how much power does drag take, does my tank catch the sand, how much water does my membrane give? [`heat_flow_checks.py`](../examples/python/heat_flow_checks.py)
- Does a field get enough water this month? [`irrigation.py`](../examples/python/irrigation.py)
- How much head does a pipe lose with turbulent flow? [`pipe_loss.py`](../examples/python/pipe_loss.py)
- Do the flows and heads of a water network balance? [`pipe_network.py`](../examples/python/pipe_network.py)
- Does a pump suit its pipes, and a heat exchanger its duty? [`pump_exchanger.py`](../examples/python/pump_exchanger.py)
- Does an orifice pass enough water for every pressure and discharge coefficient? [`robust_orifice.py`](../examples/python/robust_orifice.py)
- Does the pressure drop of a pipe stay below the pump head for every flow? [`robust_pipe.py`](../examples/python/robust_pipe.py)
- Does a pump beat the pipes for every flow and speed in their ranges? [`robust_pump_chart.py`](../examples/python/robust_pump_chart.py)
- Does a pump give enough head over its whole duty range, read on the maker's smooth curve? [`robust_pump_curve.py`](../examples/python/robust_pump_curve.py)
- Is the friction factor of a pipe right (Colebrook equation)? [`root.py`](../examples/python/root.py)
- Where does a fan settle on its duct, for any speed in a range? [`root_fan_chart.py`](../examples/python/root_fan_chart.py)
- At what angle must a water jet leave the nozzle to reach a window? [`root_jet_angle.py`](../examples/python/root_jet_angle.py)
- Where does a pump work on its pipe system (pump curve from a table)? [`root_pump_curve.py`](../examples/python/root_pump_curve.py)
- Does a new site stay within a runoff limit? [`runoff.py`](../examples/python/runoff.py)
- Does a draining tank keep enough water for one minute? [`trajectory_tank.py`](../examples/python/trajectory_tank.py)

## Heating, buildings and comfort

- Does a small building stay in its budget? [`bill.py`](../examples/python/bill.py)
- Does my room get enough fresh air, are my exits wide enough? [`building_services_checks.py`](../examples/python/building_services_checks.py)
- Is the clash list of a small building model complete? [`clash.py`](../examples/python/clash.py)
- Does the heating of a small building cover its heat losses? [`heat_loss.py`](../examples/python/heat_loss.py)
- Does my roof collect enough rain, how much energy for hot water, how much sun through my window, does my budget still hold? [`house_checks.py`](../examples/python/house_checks.py)
- Do the references in this building model hold together, and does every load reach the ground? [`model_references_house.py`](../examples/python/model_references_house.py)
- Does a wall with a thermal bridge stay above the dew point inside? [`network_wall.py`](../examples/python/network_wall.py)
- Is an entrance ramp gentle enough? [`ramp.py`](../examples/python/ramp.py)
- Does the echo of a classroom die away fast enough? [`reverberation.py`](../examples/python/reverberation.py)
- Does a classroom stay below 1000 ppm of CO₂ for every air flow? [`robust_co2.py`](../examples/python/robust_co2.py)
- Does a heat pump heat a house on a cold day? [`robust_heat_pump.py`](../examples/python/robust_heat_pump.py)
- Does an insulated pipe lose less than 500 W for every conductivity? [`robust_insulation.py`](../examples/python/robust_insulation.py)
- Is the pitch of a roof within its range for every rise and run? [`robust_roof_pitch.py`](../examples/python/robust_roof_pitch.py)
- Does a wall meet a U-value limit for every conductivity in its range? [`robust_uvalue.py`](../examples/python/robust_uvalue.py)
- At what temperature does a sunlit roof settle, for every wind? [`root_roof.py`](../examples/python/root_roof.py)
- Are there enough luminaires, will the crews finish in time, will the project stay within budget? [`site_checks.py`](../examples/python/site_checks.py)
- Do two rooms stay above 15 °C for a night after the heating stops? [`trajectory_house.py`](../examples/python/trajectory_house.py)

## Steam, turbines and heat exchangers

- Water side of a steam generator: does the heat match the steam flow? [`boiler.py`](../examples/python/boiler.py)
- How much heat does a gas flow need to reach a temperature? [`gas_heating.py`](../examples/python/gas_heating.py)
- What net power and efficiency does my steam cycle give, at least? [`rankine_cycle.py`](../examples/python/rankine_cycle.py)
- Does a heat exchanger meet its duty for every temperature difference? [`robust_lmtd.py`](../examples/python/robust_lmtd.py)
- Steam turbine: does the power match the steam flow? [`turbine.py`](../examples/python/turbine.py)
- Are the water and steam values from another program right (IAPWS-IF97)? [`water.py`](../examples/python/water.py)
- Wet steam in a condenser: is the enthalpy right? [`wet_steam.py`](../examples/python/wet_steam.py)
- Turbine with wet steam at the outlet: does the power match? [`wet_turbine.py`](../examples/python/wet_turbine.py)
- Is the power claimed for my rotor possible at all? [`wind_checks.py`](../examples/python/wind_checks.py)

## Machines and mechanical parts

- Does a ball bearing last through its duty? [`bearing.py`](../examples/python/bearing.py)
- Does a belt carry enough grain? [`conveyor.py`](../examples/python/conveyor.py)
- Can a crack found in a steel part grow suddenly? [`crack.py`](../examples/python/crack.py)
- Does my riser feed the casting, what does my ordering cost, how effective is my line, can I stack these boxes? [`factory_checks.py`](../examples/python/factory_checks.py)
- How much field does my drill cover, what strain and temperature do my sensors read, does grain slide down my chute, is my tractor strong enough? [`farm_checks.py`](../examples/python/farm_checks.py)
- How much water does my dryer remove, what does my bridge read, how hard does grain push on my silo? [`farm_instrument_checks.py`](../examples/python/farm_instrument_checks.py)
- Does a metal part survive its repeated loads? [`fatigue.py`](../examples/python/fatigue.py)
- Does every rule of a grammar take part in some text of the language? [`grammar_useless_rules.py`](../examples/python/grammar_useless_rules.py)
- Do four bolts carry a force that is away from their centre? [`joint_group.py`](../examples/python/joint_group.py)
- Does an axis finish a move in time? [`motion_profile.py`](../examples/python/motion_profile.py)
- Is a cracked plate safe for every value of its uncertain inputs? [`robust.py`](../examples/python/robust.py)
- Does a conveyor carry enough for every load area and speed? [`robust_belt.py`](../examples/python/robust_belt.py)
- Does a crane reach the right distance for every boom angle? [`robust_crane.py`](../examples/python/robust_crane.py)
- Does a lathe have enough power for every cutting condition? [`robust_cutting.py`](../examples/python/robust_cutting.py)
- Is a fine-grained steel strong enough for every grain size? [`robust_hall_petch.py`](../examples/python/robust_hall_petch.py)
- Is the noise of a machine low enough at the fence for every source level and distance? [`robust_noise.py`](../examples/python/robust_noise.py)
- Is a shaft strong enough in torsion for every torque and diameter? [`robust_shaft.py`](../examples/python/robust_shaft.py)
- Does a piston stay inside its cylinder for every crank angle? [`robust_slider_crank.py`](../examples/python/robust_slider_crank.py)
- Does an assembly keep its gap for every part within tolerance? [`robust_stackup.py`](../examples/python/robust_stackup.py)
- Does a shaft stay below yield for every bending and torsion stress? [`robust_vonmises.py`](../examples/python/robust_vonmises.py)
- Is my shaft strong enough under bending and torsion together? [`shaft_strength.py`](../examples/python/shaft_strength.py)
- Is the coil spring of a valve right? [`spring.py`](../examples/python/spring.py)
- Does a ceramic plate survive a quench? [`thermal_shock.py`](../examples/python/thermal_shock.py)
- Is the gap between a shaft and its parts right for every tolerance? [`tolerance.py`](../examples/python/tolerance.py)
- Does a program mix up units: kilometres and metres, degrees and radians, kW and W? [`units_motor_drive.py`](../examples/python/units_motor_drive.py)
- How long does my print take, what does a cut cost, can my scanner print this, does the shop temperature spoil my measurement? [`workshop_checks.py`](../examples/python/workshop_checks.py)

## Vibration

- Does a machine on an elastic foundation shake too much? [`forced_vibration.py`](../examples/python/forced_vibration.py)
- Does a machine on springs stay clear of its running speed for every stiffness and mass? [`robust_frequency.py`](../examples/python/robust_frequency.py)
- Does a machine stay within its vibration limit near resonance, for every speed, stiffness, mass, damping and unbalance in their ranges? [`robust_resonance.py`](../examples/python/robust_resonance.py)
- Does a damped spring stay within 12 cm while it swings? [`trajectory_spring.py`](../examples/python/trajectory_spring.py)
- Does a machine on a rubber mount stay within its travel while it shakes? [`trajectory_stiff_mount.py`](../examples/python/trajectory_stiff_mount.py)
- Are the natural frequencies high enough? [`vibration.py`](../examples/python/vibration.py)
- How fast do free vibrations die out? [`vibration_decay.py`](../examples/python/vibration_decay.py)

## Electrical power and wiring

- Is the solution of a small AC grid right? [`ac_grid.py`](../examples/python/ac_grid.py)
- Are the cables of a small workshop thick enough? [`cables.py`](../examples/python/cables.py)
- Are the currents and voltages of a circuit right, in DC and AC? [`circuit.py`](../examples/python/circuit.py)
- Is this one-line diagram sound? [`circuit_topology_building.py`](../examples/python/circuit_topology_building.py)
- Do the power flows of a transmission grid stay within the line limits? [`dc_power_flow.py`](../examples/python/dc_power_flow.py)
- Power flow: a load fed by one line from a strong grid. What are the voltage and its angle at the load, for every load in its range? [`equations_power_flow.py`](../examples/python/equations_power_flow.py)
- How many cable or substation failures can a hospital's power supply survive? [`failure_tolerance.py`](../examples/python/failure_tolerance.py)
- Does a blackout stop after one line is lost, and how much load is shed? [`grid_cascade.py`](../examples/python/grid_cascade.py)
- Does a resistor ladder stay within its current ratings? [`potential_network.py`](../examples/python/potential_network.py)
- How efficient is my transformer, how much power does my hydro plant give? [`power_checks.py`](../examples/python/power_checks.py)
- Does a grid have exactly one operating point near my power-flow solution, for every [`power_flow.py`](../examples/python/power_flow.py)
- Does a string of solar modules stay below the inverter limit on a cold day? [`pv_string.py`](../examples/python/pv_string.py)
- Is the voltage drop of a cable below 3 % for every current? [`robust_cable_drop.py`](../examples/python/robust_cable_drop.py)
- Does a single-phase load draw a real power within its range? [`robust_power_factor.py`](../examples/python/robust_power_factor.py)
- Does a solar panel never give more power than its inverter takes, at any voltage, light and temperature in their ranges? [`robust_solar_peak.py`](../examples/python/robust_solar_peak.py)
- Does a battery deliver no more power than a load can take, for every resistance? [`robust_split.py`](../examples/python/robust_split.py)
- Do solar panels and a battery cover a short winter day? [`storage.py`](../examples/python/storage.py)
- How much charge do my plates hold, how fast does my motor turn, how much power reaches my load, how much does my line lose? [`wiring_checks.py`](../examples/python/wiring_checks.py)

## Electronics

- Does an amplifier have a gain of about 10? [`amplifier.py`](../examples/python/amplifier.py)
- How much power does my chip use, how efficient is my cell, can my loop drive the transmitter? [`chip_checks.py`](../examples/python/chip_checks.py)
- How much faster on more processors, how fine is my converter, how deep can my quantum circuit be? [`computing_checks.py`](../examples/python/computing_checks.py)
- Does a divider stay in its window with 1 % resistors? [`divider.py`](../examples/python/divider.py)
- Does a nanowire conduct enough? [`landauer.py`](../examples/python/landauer.py)
- Does a strain-gauge amplifier stay within its output range when every part varies? [`robust_bridge.py`](../examples/python/robust_bridge.py)
- Does a voltage divider stay in the input range for every resistor tolerance? [`robust_divider.py`](../examples/python/robust_divider.py)
- Does an LED get the right current for every supply and diode voltage? [`robust_led.py`](../examples/python/robust_led.py)
- Is a filter cut-off frequency within its band for every part tolerance? [`robust_rc_filter.py`](../examples/python/robust_rc_filter.py)
- Are the currents and voltages of these SPICE circuits within their limits? [`spice_filter.py`](../examples/python/spice_filter.py)

## Logic circuits

- Do two ways of building a logic circuit give the same outputs? [`logic.py`](../examples/python/logic.py)
- A multiplier and an adder: do the output bits compute the product and the sum? [`logic_arithmetic_multipliers.py`](../examples/python/logic_arithmetic_multipliers.py)
- Do these two 16-bit adders always give the same sum? [`logic_equivalence_adders.py`](../examples/python/logic_equivalence_adders.py)
- A binary counter and a Gray-code counter: the same count at every clock step after reset? [`logic_equivalence_counters.py`](../examples/python/logic_equivalence_counters.py)
- Does the alarm counter of a pump controller always stay at 9 or below? [`logic_property_alarm_counter.py`](../examples/python/logic_property_alarm_counter.py)
- Is this logic schematic sound, and does it do what its truth table says? [`logic_schematic_adder.py`](../examples/python/logic_schematic_adder.py)
- Does this Verilog design, after synthesis, do what its spec says? [`logic_schematic_counter4.py`](../examples/python/logic_schematic_counter4.py)

## Control

- Does a system with a saturating actuator forget its starting state? [`contraction.py`](../examples/python/contraction.py)
- Is a digital controller stable as built, with its delay and rounding? [`digital_controller.py`](../examples/python/digital_controller.py)
- How far can a controlled machine drift from its target? [`drift.py`](../examples/python/drift.py)
- How often may a machine switch between two stable controllers without becoming unstable? [`dwell_time.py`](../examples/python/dwell_time.py)
- Can a feedback make a nonlinear arm exactly linear? [`feedback_linearization.py`](../examples/python/feedback_linearization.py)
- Does a controller computed with integers keep its states within bounds and never overflow? [`fixed_point_controller.py`](../examples/python/fixed_point_controller.py)
- Can a rule written for a controller be read two ways? [`grammar_alarm_rules.py`](../examples/python/grammar_alarm_rules.py)
- Does every setpoint formula have one reading, though the grammar is not LL(1)? [`grammar_lr1_setpoints.py`](../examples/python/grammar_lr1_setpoints.py)
- How much does a system shake under random forces (its H2 norm)? [`h2.py`](../examples/python/h2.py)
- How much can a disturbance shake a system (its H-infinity gain)? [`hinf.py`](../examples/python/hinf.py)
- Can an integer overflow in a controller, or a table of cases leave an input out? [`integer_ranges_pi.py`](../examples/python/integer_ranges_pi.py)
- From which starting states does a controller never saturate its motor, whatever the disturbance? [`invariant_ellipsoid.py`](../examples/python/invariant_ellipsoid.py)
- How far from the best is the gain of a position servo (LQR)? [`lqr_servo.py`](../examples/python/lqr_servo.py)
- Is a system that moves in steps stable? [`lyapunov.py`](../examples/python/lyapunov.py)
- Is a system that moves continuously stable? [`lyapunov_continuous.py`](../examples/python/lyapunov_continuous.py)
- Does a state machine give the same outputs as another for every sequence of inputs? [`mealy_crossing.py`](../examples/python/mealy_crossing.py)
- Can a system give back more energy than it received (passivity)? [`passivity.py`](../examples/python/passivity.py)
- Does a controller hold a mass on a spring and a damper? [`pid.py`](../examples/python/pid.py)
- Is a control loop stable for every response time of its task up to a bound? [`response_time.py`](../examples/python/response_time.py)
- Does a control loop overshoot less than 10 % for every damping? [`robust_overshoot.py`](../examples/python/robust_overshoot.py)
- Does a control loop keep its steady error small for every plant gain? [`robust_servo.py`](../examples/python/robust_servo.py)
- Does a control loop settle within 2 s for every damping and speed? [`robust_settling.py`](../examples/python/robust_settling.py)
- Is a loop with a saturating or uncertain actuator stable, whatever its exact nonlinearity? [`sector.py`](../examples/python/sector.py)
- How far can a position servo lag its planned motion? [`servo_tracking.py`](../examples/python/servo_tracking.py)
- Does a positioning stage hold its target despite an unknown load? [`sliding_mode.py`](../examples/python/sliding_mode.py)
- Can unmodelled actuator dynamics destabilise a servo (small gain)? [`small_gain.py`](../examples/python/small_gain.py)
- Is a nonlinear system (polynomial forces, a hardening spring) stable, and how far can its states go? [`sos_lyapunov.py`](../examples/python/sos_lyapunov.py)
- Where is a nonlinear system stable (a softening spring near rest), and is a system that moves in steps with polynomial updates stable? [`sos_region.py`](../examples/python/sos_region.py)
- Can a controller get stuck, choose between two actions, or never reach a state? [`state_machine_tank.py`](../examples/python/state_machine_tank.py)

## Cars

- Does a car stop in time? [`braking.py`](../examples/python/braking.py)
- Enough pull in first gear, how wrong is my speedometer, how efficient is my engine? [`car_checks.py`](../examples/python/car_checks.py)
- Is the gap to the car in front enough? [`following.py`](../examples/python/following.py)
- Can a car climb a 12 % grade? [`grade.py`](../examples/python/grade.py)
- When does my vehicle tip, how hard is the crash pulse, how much does braking give back, how long does it charge? [`road_checks.py`](../examples/python/road_checks.py)
- Does a car stop in time for every speed, reaction and grip in their ranges? [`robust_braking.py`](../examples/python/robust_braking.py)
- Does an electric car reach 300 km for every battery and consumption? [`robust_ev_range.py`](../examples/python/robust_ev_range.py)
- Is a car safe from rolling over for every load height? [`robust_rollover.py`](../examples/python/robust_rollover.py)
- Does a car wheel stay within its travel after a bump? [`trajectory_suspension.py`](../examples/python/trajectory_suspension.py)
- How far does my electric car go, can it take this curve, does it reach that speed? [`vehicle_checks.py`](../examples/python/vehicle_checks.py)

## Aircraft and satellites

- Can I glide there, how fast am I really flying, is my stage strong enough, do I escape? [`aircraft_checks.py`](../examples/python/aircraft_checks.py)
- Does a fuselage frame hold under every mix of pressure, manoeuvre and gust? [`combinations_frame.py`](../examples/python/combinations_frame.py)
- How tight can I turn, how much thrust at sea level, does my battery last the eclipse, how light is my tie? [`craft_checks.py`](../examples/python/craft_checks.py)
- Can my aircraft fly that far, my spacecraft reach that orbit, my skin take the heat? [`flight_performance.py`](../examples/python/flight_performance.py)
- Does a banked turn stay within the load factor limit? [`robust_bank_turn.py`](../examples/python/robust_bank_turn.py)
- Can an aircraft fly the route for every fuel burn and lift-to-drag ratio? [`robust_breguet.py`](../examples/python/robust_breguet.py)
- Is the approach speed above the stall speed for every weight and air density? [`robust_stall.py`](../examples/python/robust_stall.py)
- Where is a satellite on its orbit (Kepler equation)? [`root_kepler.py`](../examples/python/root_kepler.py)
- Is the approach speed above the stall speed? [`stall.py`](../examples/python/stall.py)
- Is a wing box strong enough in torsion? [`torsion_box.py`](../examples/python/torsion_box.py)
- Is a small aircraft loaded within its limits? [`weight_balance.py`](../examples/python/weight_balance.py)

## Ships

- Does the cargo fit? [`deadweight.py`](../examples/python/deadweight.py)
- Can a loaded ship go up the river? [`draught.py`](../examples/python/draught.py)
- Is a box-shaped barge stable? [`floating.py`](../examples/python/floating.py)
- How fast do the waves travel, how deep may my submersible go, how far does my fuel take me, does my mooring hold in the wind? [`harbour_checks.py`](../examples/python/harbour_checks.py)
- Do mooring lines hold a ship for every wind? [`robust_mooring.py`](../examples/python/robust_mooring.py)
- Is the engine strong enough for every hull resistance and speed? [`robust_propulsion.py`](../examples/python/robust_propulsion.py)
- Does a ship keep enough righting arm for every heel? [`robust_righting_arm.py`](../examples/python/robust_righting_arm.py)
- Does a ship keep its stability margin for every loading? [`robust_ship.py`](../examples/python/robust_ship.py)
- Do I arrive on time, can my vehicle hover under water, does my cushion lift, is my engine big enough? [`sea_checks.py`](../examples/python/sea_checks.py)
- Does my loading keep the trim, my hull hold the bending, my ship have fuel enough? [`ship_checks.py`](../examples/python/ship_checks.py)

## Chemical and food processes

- Where does a chemical reaction stop? [`chemical_equilibrium.py`](../examples/python/chemical_equilibrium.py)
- How hot is my flame, how much does my reactor convert, what does my bed cost in pressure? [`chemical_process.py`](../examples/python/chemical_process.py)
- Does a distillation column reach its purity? [`column.py`](../examples/python/column.py)
- How much of a mixture turns to vapour when it is separated? [`flash.py`](../examples/python/flash.py)
- Is a feed mix the cheapest? [`lp_optimal.py`](../examples/python/lp_optimal.py)
- How much metal does my cell plate, is my residue washed, does my heap stand? [`metal_checks.py`](../examples/python/metal_checks.py)
- Does this rock pay, how hot must my furnace be? [`ore_checks.py`](../examples/python/ore_checks.py)
- Has my tank settled, does my burner get enough air, what does capture leave, how clean is my water? [`process_checks.py`](../examples/python/process_checks.py)
- How hot does my reactor get, is my sludge old enough, how long does my pack last, is my discharge within its limit? [`reactor_checks.py`](../examples/python/reactor_checks.py)
- Is a reaction fast enough for every temperature and activation energy? [`robust_arrhenius.py`](../examples/python/robust_arrhenius.py)
- Does a stirred tank reactor reach its conversion for every rate and residence time? [`robust_reactor.py`](../examples/python/robust_reactor.py)
- Does a sterilisation reach 12 log reductions for every temperature? [`robust_sterilize.py`](../examples/python/robust_sterilize.py)
- Does a batch make enough product for every yield? [`robust_yield.py`](../examples/python/robust_yield.py)
- Which terms does a reaction rate need, and is there a simpler law that fits the data? [`sparse_model.py`](../examples/python/sparse_model.py)
- Are twelve decimal reductions enough? [`sterilization.py`](../examples/python/sterilization.py)

## Biotechnology and health

- Does a fermenter get enough oxygen? [`aeration.py`](../examples/python/aeration.py)
- How long does my enzyme last, can my culture reach its target, is my buffer exchanged, does my column hold the batch? [`biofactory_checks.py`](../examples/python/biofactory_checks.py)
- Does my pump give the dose, is my dilution flow right, how much ultrasound comes back? [`biomedical_checks.py`](../examples/python/biomedical_checks.py)
- Does my lagoon clean enough, does my sensor see this, does light reach my algae? [`bioprocess_checks.py`](../examples/python/bioprocess_checks.py)
- Does my stimulator reach the nerve, how hard does the muscle pull, how much blood flows, is every beat in range? [`body_checks.py`](../examples/python/body_checks.py)
- Are the activation times, APD and conduction velocity read off my traces right? [`cardiac_activation.py`](../examples/python/cardiac_activation.py)
- Does a bidomain solver with a bath converge to the exact solution at its formal order? [`cardiac_bath_verification.py`](../examples/python/cardiac_bath_verification.py)
- Is my mesh fine enough for every patient of the cohort, not only the one I studied? [`cardiac_cohort_mesh_study.py`](../examples/python/cardiac_cohort_mesh_study.py)
- Is my credibility plan consistent with its model risk? [`cardiac_credibility_plan.py`](../examples/python/cardiac_credibility_plan.py)
- Does my simulated activation map agree with the measured one? [`cardiac_map_validation.py`](../examples/python/cardiac_map_validation.py)
- Is the numerical error of a published cardiac result covered by its grid study? [`cardiac_published_studies.py`](../examples/python/cardiac_published_studies.py)
- Does a cardiac solver converge to the exact solution at its formal order? [`cardiac_verification.py`](../examples/python/cardiac_verification.py)
- Do my cells grow fast enough, is my sensor bound, are my carriers loaded, can I keep harvesting? [`cell_checks.py`](../examples/python/cell_checks.py)
- Do repeated doses of a drug stay in range? (Not medical advice.) [`dosing.py`](../examples/python/dosing.py)
- Will my screening find something, does my chemostat wash out, does my enemy hold the pest, how fast do my particles move? [`ecology_checks.py`](../examples/python/ecology_checks.py)
- Is my enzyme fast enough, does my fermenter produce enough, how much product do I keep? [`fermentation_checks.py`](../examples/python/fermentation_checks.py)
- Does my material routine give the stress of the Guccione law? [`guccione_material_test.py`](../examples/python/guccione_material_test.py)
- Does my mechanics code give the exact uniaxial response of an incompressible myocardium [`guccione_uniaxial_test.py`](../examples/python/guccione_uniaxial_test.py)
- Does my cardiac code run the N-version benchmark as defined, and is it converged? [`niederer_benchmark.py`](../examples/python/niederer_benchmark.py)
- Are 30 cycles enough? [`pcr.py`](../examples/python/pcr.py)
- Is an AFM cantilever stiffness in spec for every thickness? [`robust_cantilever.py`](../examples/python/robust_cantilever.py)
- Is the Debye length short enough for a sensor for every salt level? [`robust_debye.py`](../examples/python/robust_debye.py)
- Does a defibrillator deliver an energy within its window? [`robust_defibrillator.py`](../examples/python/robust_defibrillator.py)
- Does a dialysis session reach its dose for every clearance and body water? [`robust_dialysis.py`](../examples/python/robust_dialysis.py)
- Does a fermenter supply enough oxygen for every transfer rate? [`robust_fermenter.py`](../examples/python/robust_fermenter.py)
- Does a drug infusion stay in the safe window for every patient clearance? [`robust_infusion.py`](../examples/python/robust_infusion.py)
- Do bacteria grow faster than they are washed out, for every food level? [`robust_monod.py`](../examples/python/robust_monod.py)
- At what food concentration do bacteria grow fast enough (Monod curve)? [`root_monod.py`](../examples/python/root_monod.py)
- Does oxygen reach every cell of a scaffold? [`scaffold.py`](../examples/python/scaffold.py)
- Does my dosing accumulate too much, does my implant shield the bone, is the bone strained within its band, does my nozzle hurt the cells? [`therapy_checks.py`](../examples/python/therapy_checks.py)

## Environment and waste

- Does a digester give enough energy? [`biogas.py`](../examples/python/biogas.py)
- Is a compost mix in the right C:N range? [`compost.py`](../examples/python/compost.py)
- Is my chimney tall enough, how long does my landfill last, does my solar panel pay back its energy? [`environment_checks.py`](../examples/python/environment_checks.py)
- Is soil that a child might eat safe enough (hazard index)? [`hazard.py`](../examples/python/hazard.py)
- How much CO₂ does my fuel make, how warm is a planet, how low does oxygen fall in my river, how much can recycling give? [`planet_checks.py`](../examples/python/planet_checks.py)
- How polluted is the city air, the lake, how good is my compost blend, what is the risk from my well? [`pollution_checks.py`](../examples/python/pollution_checks.py)
- Does a town reach its recycling target? [`recycling.py`](../examples/python/recycling.py)
- Is a polluted soil clean in time? [`remediation.py`](../examples/python/remediation.py)
- Is my wetland large enough, how much does my sorbent hold, is my release large enough, is my biofilter overloaded? [`remediation_checks.py`](../examples/python/remediation_checks.py)
- Does a digester keep the sludge long enough for every inflow? [`robust_digester.py`](../examples/python/robust_digester.py)
- Does a river stay below its limit downstream of a discharge for every flow? [`robust_discharge.py`](../examples/python/robust_discharge.py)
- Is the ground-level pollution below its limit for every weather? [`robust_plume.py`](../examples/python/robust_plume.py)
- Does an activated sludge plant keep its food-to-biomass ratio in range? [`robust_sludge.py`](../examples/python/robust_sludge.py)
- Does a sprayer stay within the label rate for every flow and speed? [`robust_sprayer.py`](../examples/python/robust_sprayer.py)
- Does a sprayer stay within the label rate? [`sprayer.py`](../examples/python/sprayer.py)

## Nuclear and radiation

- Is this 3D mesh fine enough? [`brick_source_block.py`](../examples/python/brick_source_block.py)
- Is the multiplication factor of a small reactor model in its range? [`k_eff.py`](../examples/python/k_eff.py)
- Are a steam generator, a containment and nuclear pressure equipment within their limits? [`nuclear_plant.py`](../examples/python/nuclear_plant.py)
- Is a reactor calculation subcritical, inside the range of the experiments that validate it? [`nuclear_validation.py`](../examples/python/nuclear_validation.py)
- How wrong can a finite element neutron flux be? [`plate_error_diffusion.py`](../examples/python/plate_error_diffusion.py)
- How wrong can a finite element neutron flux be in a plate of two materials? [`plate_error_reflector.py`](../examples/python/plate_error_reflector.py)
- What is the average neutron flux around a control-rod channel, within a guaranteed range? [`plate_rod_channel.py`](../examples/python/plate_rod_channel.py)
- Has a radioactive source decayed enough for every half-life in its range? [`robust_decay.py`](../examples/python/robust_decay.py)
- Can the cooling remove the decay heat one hour after shutdown? [`robust_decay_heat.py`](../examples/python/robust_decay_heat.py)
- Is a shield thick enough for every source strength and attenuation? [`robust_shield.py`](../examples/python/robust_shield.py)
- Does a spent-fuel pool stay below 60 °C for ten hours after its cooling stops? [`trajectory_pool.py`](../examples/python/trajectory_pool.py)
- Are the doses of a worker within the rules of their country? [`worker_dose.py`](../examples/python/worker_dose.py)

## Reliability, risk and quality

- Does every claim of a safety or assurance argument rest on evidence that passes? [`assurance_case_tank.py`](../examples/python/assurance_case_tank.py)
- Loss of cooling in a plant: is it less likely than 1 in 1,000 per year? [`fault_tree_cooling.py`](../examples/python/fault_tree_cooling.py)
- A protection system with 2-out-of-3 voting: three pressure sensors watch a vessel, and the system acts when at least 2 of them see high pressure. It fails to act if at least 2 of the 3 sensors fail, or if both of its two relief valves fail. Is a failure to act on demand less likely than 1 in 50,000? [`fault_tree_voting.py`](../examples/python/fault_tree_voting.py)
- Is my calibration right over the span, how dense is my packing, when can I read my thermometer, how fast should my model run? [`instrument_checks.py`](../examples/python/instrument_checks.py)
- How uncertain is my measurement result, given the uncertainty of each input? [`measurement_uncertainty.py`](../examples/python/measurement_uncertainty.py)
- How likely is an accident with several causes? [`risk.py`](../examples/python/risk.py)
- Does a reserve cover the expected cost of the risks? [`risk_reserve.py`](../examples/python/risk_reserve.py)
- Is a process capable for every mean and spread in range? [`robust_capability.py`](../examples/python/robust_capability.py)
- Does a plan to accept or refuse batches of parts work? [`sampling.py`](../examples/python/sampling.py)

## Surveying and drawings

- Is an interpolated height right? [`contour.py`](../examples/python/contour.py)
- Is this shaft drawing dimensioned right? [`dimension_chain_shaft.py`](../examples/python/dimension_chain_shaft.py)
- Do the GD&T frames on this drawing follow the datum rules? [`feature_control_bracket.py`](../examples/python/feature_control_bracket.py)
- How much does my map stretch, how large is my levelling correction, how far can I see, do my photographs overlap? [`mapping_checks.py`](../examples/python/mapping_checks.py)
- Is the area of a parcel right? [`parcel_area.py`](../examples/python/parcel_area.py)
- Where am I from three distances, how wrong is my receiver clock, how big is this on the ground, what is the horizontal distance? [`position_checks.py`](../examples/python/position_checks.py)
- Is a triangular parcel area within tolerance for every side error? [`robust_heron.py`](../examples/python/robust_heron.py)
- Is a surveyed parcel area within its tolerance for every measuring error? [`robust_parcel.py`](../examples/python/robust_parcel.py)
- Is a horizontal distance within tolerance for every measuring error? [`robust_slope_distance.py`](../examples/python/robust_slope_distance.py)
- Is a building height measured by angle within its tolerance? [`robust_survey_height.py`](../examples/python/robust_survey_height.py)
- Is an angle found from three measured sides within its tolerance? [`robust_triangle_angle.py`](../examples/python/robust_triangle_angle.py)
- Does my levelling loop close, do my control points fit, are my drone pixels small enough? [`survey_checks.py`](../examples/python/survey_checks.py)
- Is a traverse corrected by the Bowditch rule? [`traverse.py`](../examples/python/traverse.py)

## Materials, light and thin films

- Does a deposition recipe reach the film thickness? [`ald.py`](../examples/python/ald.py)
- Are the layers of a mirror a quarter wave thick? [`bragg.py`](../examples/python/bragg.py)
- How much current does my film carry, how much does my block strain, how many electrons in my wafer, how strong is my steel? [`film_checks.py`](../examples/python/film_checks.py)
- Will my ceramic part break, my plastic part creep too far, my composite be stiff enough? [`material_checks.py`](../examples/python/material_checks.py)
- How many of my chips are good, how fast does my cantilever vibrate, how much mass did my sensor catch? [`nano_checks.py`](../examples/python/nano_checks.py)
- How big are my crystals, how wide is my gap, how much surface do my particles have, how much current leaks? [`nanoscale_checks.py`](../examples/python/nanoscale_checks.py)
- How high is the confined level, does my island block single electrons, what pressure is in a nanobubble, how thick is my film? [`quantum_checks.py`](../examples/python/quantum_checks.py)
- Does a film reach its thickness for every growth per cycle in its range? [`robust_ald.py`](../examples/python/robust_ald.py)
- How much does light bend when it passes from water into glass? [`robust_refraction.py`](../examples/python/robust_refraction.py)
- Does my alloy match the substrate, how much does my board shrink, does my trace still conduct, how far does my stack move? [`solid_checks.py`](../examples/python/solid_checks.py)

## Communications

- How many lines does a small call centre need? [`erlang.py`](../examples/python/erlang.py)
- Does the light of a fibre link reach the receiver? [`fibre.py`](../examples/python/fibre.py)
- Does my radio link close, does my channel carry the bit rate, is my window big enough? [`link_checks.py`](../examples/python/link_checks.py)
- How long do packets wait, how reliable is my coded bit, how much gets through a shared channel, how fine is my rounding? [`network_checks.py`](../examples/python/network_checks.py)
- Is my transmitter within its limit, am I in the far field, how long do molecules take, how long is my orbit? [`radio_checks.py`](../examples/python/radio_checks.py)
- Does enough light reach the end of a fibre for every loss? [`robust_fibre.py`](../examples/python/robust_fibre.py)
- Does a radio link receive enough power for every distance and gain? [`robust_link.py`](../examples/python/robust_link.py)
- Can a channel carry the data rate for every noise level? [`robust_shannon.py`](../examples/python/robust_shannon.py)

## Money, projects and planning

- Does a production plan break even? [`break_even.py`](../examples/python/break_even.py)
- Are the NPV and IRR of a retrofit investment right? [`cash_flow.py`](../examples/python/cash_flow.py)
- What is my bond worth, does my bank hold enough capital, can my fund spend this much? [`finance_checks.py`](../examples/python/finance_checks.py)
- Does a monthly payment repay a loan? [`loan.py`](../examples/python/loan.py)
- Is an ore blend the cheapest that meets the tonnage and metal targets? [`lp_blend.py`](../examples/python/lp_blend.py)
- Do I reach my savings goal, what forward rate is fair, does my project pay at the carbon price, is my pool large enough? [`money_checks.py`](../examples/python/money_checks.py)
- What do I really earn, how risky is my fund, what will my loan cost in losses, what did two years give? [`rate_checks.py`](../examples/python/rate_checks.py)
- Does a project finish within budget for every cost performance in range? [`robust_budget.py`](../examples/python/robust_budget.py)
- Is a mortgage payment affordable for every interest rate? [`robust_mortgage.py`](../examples/python/robust_mortgage.py)
- Is a project worth it for every rate and cash flow in their ranges? [`robust_npv.py`](../examples/python/robust_npv.py)
- Does a mine deliver its contract for every grade and recovery? [`robust_ore.py`](../examples/python/robust_ore.py)
- Does a task finish before its deadline for every estimate in range? [`robust_pert.py`](../examples/python/robust_pert.py)
- Does an investment beat inflation by 1 % for every rate? [`robust_real_return.py`](../examples/python/robust_real_return.py)
- Is the rate of return of a project right? [`root_irr.py`](../examples/python/root_irr.py)
- What is the shortest route in a small network? [`route.py`](../examples/python/route.py)
- What is the shortest plan of a small project? [`schedule.py`](../examples/python/schedule.py)
- Can a warehouse keep 40 kinds of bolts instead of 134, at a proved cost? [`variety_reduction.py`](../examples/python/variety_reduction.py)
- How many places does a waiting line need? [`waiting_line.py`](../examples/python/waiting_line.py)

## How wrong can a computer model be?

- How far can a finite element answer for a heated rod be from the true one? [`bar_error_heated_rod.py`](../examples/python/bar_error_heated_rod.py)
- How wrong is a finite element model of a solid block? [`elastic_block_error.py`](../examples/python/elastic_block_error.py)
- How wrong is a finite element model of a plate? [`elastic_cantilever_error.py`](../examples/python/elastic_cantilever_error.py)
- Is a floating-point answer close enough to the exact one? [`linear_system.py`](../examples/python/linear_system.py)
- Does a code reach its formal order, and how large is the numerical error of a result? [`mesh_study.py`](../examples/python/mesh_study.py)
- How wrong can a finite element solution be? [`plate_error_heat.py`](../examples/python/plate_error_heat.py)
- Does the output of a neural network meet a linear property for every input of a box? [`relu_proof.py`](../examples/python/relu_proof.py)
- Does the temperature of a heated plate stay below its limit everywhere? [`sparse_system_plate.py`](../examples/python/sparse_system_plate.py)
- Do the outputs of a neural network stay within bounds for every input in a range? [`surrogate_bounds.py`](../examples/python/surrogate_bounds.py)
- Do the outputs of a neural network stay within bounds for every input in a range? [`surrogate_float.py`](../examples/python/surrogate_float.py)
- Is this mesh fine enough? [`tri_angle_torsion.py`](../examples/python/tri_angle_torsion.py)
- How good is a Zienkiewicz–Zhu error estimate? [`tri_zz_effectivity.py`](../examples/python/tri_zz_effectivity.py)
- Is a model's error, seen through one experiment, within what the use allows? [`validation_comparison.py`](../examples/python/validation_comparison.py)

## Several fields at once

- Can a grammar of a programming language read one text two ways? [`grammar_antlr.py`](../examples/python/grammar_antlr.py)
- One small example per field for the newer checks [`new_checks_by_field.py`](../examples/python/new_checks_by_field.py)
- Does my city's air, my tap water or my workshop's noise comply with the law? [`regulation_checks.py`](../examples/python/regulation_checks.py)
