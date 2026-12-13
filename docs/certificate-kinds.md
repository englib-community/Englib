# Certificate kinds and languages

[Back to the overview](../README.md)

| Language | Example | Notes |
|---|---|---|
| Python | [`examples/python`](../examples/python) | stdlib only; producers in the [`englib-cert`](../python) package |
| Jupyter | [`Englib_truss_certificates.ipynb`](../examples/python/Englib_truss_certificates.ipynb) | certifies a **floating-point** numpy solve |
| C++ | [`examples/cpp`](../examples/cpp) | C++17, overflow-checked rationals; equilibrium, stability, discrete-time Lyapunov |
| Fortran | [`examples/fortran`](../examples/fortran) | Fortran 2018, overflow-checked rationals; equilibrium, stability, discrete-time Lyapunov |
| Java | [`examples/java`](../examples/java) | single file, Java 17+, `BigInteger`; same three kinds |
| Rust | [`examples/rust`](../examples/rust) | no dependencies, checked `i128`; same three kinds |

One hundred and nineteen certificate kinds:

| `kind` | Claim | Example producer |
|---|---|---|
| `truss-equilibrium` | a claimed state is in static equilibrium | all languages |
| `truss-design` | equilibrium, and every member passes strength and a chosen, versioned buckling law | [`truss_design.py`](../examples/python/truss_design.py) |
| `truss-stability` | the truss carries every load (right inverse of `[A ∣ E]`, or an assembly sequence) or is a mechanism | [`truss_stability.py`](../examples/python/truss_stability.py) |
| `dlti-lyapunov` | `x[k+1] = A x[k]` is exponentially stable with rate `ρ` | [`lyapunov.py`](../examples/python/lyapunov.py) |
| `dlti-switched-lyapunov` | `x[k+1] = A_{s(k)} x[k]` is exponentially stable for every switching sequence (for example a delay that changes at every step) | [`digital_controller.py`](../examples/python/digital_controller.py) |
| `dlti-dwell-time` | `x[k+1] = A_{s(k)} x[k]` decays when any two switches are at least `τ` steps apart, even if switching at every step is unstable | [`dwell_time.py`](../examples/python/dwell_time.py) |
| `dlti-bounded-real` | the energy gain (`H∞`) from a disturbance `w` to an output `z` is at most `γ` | [`hinf.py`](../examples/python/hinf.py) |
| `ctlti-bounded-real` | the same for a continuous-time system `ẋ = A x + B w` | [`hinf.py`](../examples/python/hinf.py) |
| `dlti-h2` | the squared `H₂` norm (energy of the impulse responses) is at most `ν` | [`h2.py`](../examples/python/h2.py) |
| `ctlti-h2` | the same in continuous time | [`h2.py`](../examples/python/h2.py) |
| `dlti-lqr` | a state feedback `u = F x` costs at most `x₀ᵀPx₀`, no input sequence costs less than `x₀ᵀPl x₀`, so the gain is within `1 + gap` of the best (linear-quadratic regulator) | [`lqr_servo.py`](../examples/python/lqr_servo.py) |
| `servo-tracking` | a servo's following error and command correction stay within their limits at every step, for every planned motion of the model, under bounded loads and feedforward errors | [`servo_tracking.py`](../examples/python/servo_tracking.py) |
| `dlti-small-gain` | two systems in a loop, each with a proved energy gain, `γ₁γ₂ < 1`: the loop cannot build up energy (robust stability against unmodelled dynamics) | [`small_gain.py`](../examples/python/small_gain.py) |
| `feedback-linearization` | a feedback makes a polynomial system exactly linear in new coordinates (`ż = A z + B v`); with a gain and a Lyapunov certificate, the coordinates decay | [`feedback_linearization.py`](../examples/python/feedback_linearization.py) |
| `sliding-mode` | a sliding-mode design reaches its boundary layer in time and keeps the tracking error bounded, for every model error within a bound | [`sliding_mode.py`](../examples/python/sliding_mode.py) |
| `dlti-passivity` | the system cannot create energy: from rest, the energy put in (`Σ w · z`) is never negative, with input and output excesses `ν`, `ρ` | [`passivity.py`](../examples/python/passivity.py) |
| `ctlti-passivity` | the same in continuous time | [`passivity.py`](../examples/python/passivity.py) |
| `dlti-invariant-ellipsoid` | a safe operating region: a state that starts in the ellipsoid stays in it under bounded disturbances, and every command and state stays within its limit there | [`invariant_ellipsoid.py`](../examples/python/invariant_ellipsoid.py) |
| `ctlti-invariant-ellipsoid` | the same in continuous time | [`invariant_ellipsoid.py`](../examples/python/invariant_ellipsoid.py) |
| `dlti-dwell-time-disturbance` | a machine that switches between stable modes, slowly enough, under bounded disturbances: every state stays bounded | [`dwell_time.py`](../examples/python/dwell_time.py) |
| `dlti-switched-invariant-ellipsoid` | the same for a closed loop that changes among several modes at every step (for example a payload picked up and dropped) | [`invariant_ellipsoid.py`](../examples/python/invariant_ellipsoid.py) |
| `dlti-sector` | a loop with a nonlinear part (saturation, dead zone, uncertain actuator gain) is stable for every nonlinearity in a sector | [`sector.py`](../examples/python/sector.py) |
| `ctlti-sector` | the same in continuous time | [`sector.py`](../examples/python/sector.py) |
| `ctlti-popov` | a loop with a fixed nonlinear part (a spring that hardens, a saturation) is stable: less conservative than the circle criterion | [`sector.py`](../examples/python/sector.py) |
| `sos-lyapunov` | a nonlinear system with polynomial forces (a hardening spring, a cubic damper) is stable, with a bound on every state | [`sos_lyapunov.py`](../examples/python/sos_lyapunov.py) |
| `sos-region` | a nonlinear system that is not stable everywhere (a softening spring) returns to rest from every start in a region | [`sos_region.py`](../examples/python/sos_region.py) |
| `dt-sos-lyapunov` | a nonlinear system that moves in steps (a sampled system, a cascade) is stable, globally or in a region | [`sos_region.py`](../examples/python/sos_region.py) |
| `ctlti-lyapunov` | `ẋ = A x` is exponentially stable with decay rate `α` | [`lyapunov_continuous.py`](../examples/python/lyapunov_continuous.py) |
| `controllability` | the inputs can steer every state; the sensors can see every state | Python producer (`controllability_certificate`) |
| `dc-power-flow` | a DC power flow solution, every line within its limit; optionally N−1 secure | [`dc_power_flow.py`](../examples/python/dc_power_flow.py) |
| `vibration-frequency` | every natural frequency is at least `√λ / 2π` | [`vibration.py`](../examples/python/vibration.py) |
| `vibration-decay` | every free vibration decays at least like `e^{−αt}` | [`vibration_decay.py`](../examples/python/vibration_decay.py) |
| `forced-vibration` | the steady-state response to `F cos Ωt` stays within amplitude limits | [`forced_vibration.py`](../examples/python/forced_vibration.py) |
| `static-equilibrium` | applied loads and reactions balance (3D, within tolerances) | [`equilibrium.py`](../examples/python/equilibrium.py) |
| `k-eff-bounds` | the multiplication factor `k` of a reactor model lies in a bracket | [`k_eff.py`](../examples/python/k_eff.py) |
| `k-eff-validation` | a calculation is subcritical; **refused outside the range of its benchmarks** | [`nuclear_validation.py`](../examples/python/nuclear_validation.py) |
| `core-cooling` | accident results respect the criteria of a country (United States; France, from a guide) | [`nuclear_validation.py`](../examples/python/nuclear_validation.py) |
| `beam` | bending stress and deflection within limits | [`beam_frame.py`](../examples/python/beam_frame.py) |
| `frame` | a plane frame is in equilibrium and every member is strong enough | [`beam_frame.py`](../examples/python/beam_frame.py) |
| `space-frame` | a frame in three dimensions is in equilibrium (six components at every member and node) and every member is strong enough in its own axes (axial force, two shears, torque, two bending moments) | [`space_frame.py`](../examples/python/space_frame.py) |
| `pump` | flow, suction and motor of a pump; **refused outside the tests** | [`pump_exchanger.py`](../examples/python/pump_exchanger.py) |
| `heat-exchanger` | enough heat passes between two streams; **refused outside the tests** | [`pump_exchanger.py`](../examples/python/pump_exchanger.py) |
| `circuit` | currents and voltages of a circuit (direct or alternating current) within limits | [`circuit.py`](../examples/python/circuit.py) |
| `fatigue` | damage of repeated loads within a limit; **refused outside the tests** | [`fatigue.py`](../examples/python/fatigue.py) |
| `pipe-loss` | head loss of a pipe within a limit; **refused outside the tests** | [`pipe_loss.py`](../examples/python/pipe_loss.py) |
| `drift` | a controlled machine never goes beyond its limits | [`drift.py`](../examples/python/drift.py) |
| `footing` | pressure and settlement of a footing within limits | [`footing.py`](../examples/python/footing.py) |
| `heat-loss` | the heating of a building is strong enough | [`heat_loss.py`](../examples/python/heat_loss.py) |
| `flash` | the share of vapour of a mixture lies in a bracket | [`flash.py`](../examples/python/flash.py) |
| `storage` | solar panels and a battery meet a demand | [`storage.py`](../examples/python/storage.py) |
| `tolerance` | a weighted sum of parts with tolerances stays within limits | [`tolerance.py`](../examples/python/tolerance.py) |
| `formula-cases` | a design rule written as a table of cases has no gap and no overlap; each formula is defined on its region, within limits, monotone, and the cases meet without a jump | [`formula_cases.py`](../examples/python/formula_cases.py) |
| `modal-combination` | the SRSS or CQC combination of modal peaks lies between claimed bounds (each correlation bracketed exactly) | [`modal_combination.py`](../examples/python/modal_combination.py) |
| `rc-interaction` | planes of strain of a reinforced concrete section, each within the strain limits, give exactly the claimed axial force and moment (points of its interaction diagram; no code rule) | [`rc_interaction.py`](../examples/python/rc_interaction.py) |
| `concrete-section` | a reinforced concrete section carries a moment and its steel yields first (no standard is checked) | [`concrete_section.py`](../examples/python/concrete_section.py) |
| `schedule` | a plan is possible and no plan is shorter | [`schedule.py`](../examples/python/schedule.py) |
| `floating` | a box-shaped barge comes back after a tilt | [`floating.py`](../examples/python/floating.py) |
| `cable` | a cable carries a uniform load and does not sag too much | [`cable.py`](../examples/python/cable.py) |
| `storeys` | a building pushed sideways by given forces is strong and stiff enough (no standard is checked) | [`storeys.py`](../examples/python/storeys.py) |
| `logic` | two circuits of NAND gates give the same outputs | [`logic.py`](../examples/python/logic.py) |
| `amplifier` | the gain of an amplifier with feedback stays within limits | [`amplifier.py`](../examples/python/amplifier.py) |
| `queue` | a waiting line with few places loses few customers | [`waiting_line.py`](../examples/python/waiting_line.py) |
| `sampling` | both risks of a sampling plan are small | [`sampling.py`](../examples/python/sampling.py) |
| `dosing` | repeated doses stay between two concentrations (not medical advice) | [`dosing.py`](../examples/python/dosing.py) |
| `ac-grid` | a grid in alternating current gives the powers asked, within its limits | [`ac_grid.py`](../examples/python/ac_grid.py) |
| `spring` | the stress of a coil spring is allowed and its coils do not touch | [`spring.py`](../examples/python/spring.py) |
| `joint-group` | a group of bolts or welds carries its load (no standard is checked) | [`joint_group.py`](../examples/python/joint_group.py) |
| `pid` | a controller with three actions keeps a mass stable | [`pid.py`](../examples/python/pid.py) |
| `chemical-equilibrium` | a chemical reaction stops inside a bracket | [`chemical_equilibrium.py`](../examples/python/chemical_equilibrium.py) |
| `column` | a distillation column has enough ideal stages | [`column.py`](../examples/python/column.py) |
| `braking` | a car stops within a free distance | [`braking.py`](../examples/python/braking.py) |
| `route` | no route between two places is shorter | [`route.py`](../examples/python/route.py) |
| `risk` | the chance of an accident is below a limit | [`risk.py`](../examples/python/risk.py) |
| `bill` | a bill of quantities stays within a budget | [`bill.py`](../examples/python/bill.py) |
| `water` | a water or steam state agrees with IAPWS-IF97, inside its range | [`water.py`](../examples/python/water.py) |
| `boiler` | a heat power turns a steam flow of feed water into steam (IAPWS-IF97 values) | [`boiler.py`](../examples/python/boiler.py) |
| `turbine` | a steam flow through a turbine gives a shaft power (IAPWS-IF97 values) | [`turbine.py`](../examples/python/turbine.py) |
| `wet-steam` | the enthalpy of wet steam (IAPWS-IF97 on the saturation line) | [`wet_steam.py`](../examples/python/wet_steam.py) |
| `wet-turbine` | a steam flow through a turbine with a wet outlet gives a shaft power | [`wet_turbine.py`](../examples/python/wet_turbine.py) |
| `cables` | every circuit stays within its voltage-drop limit | [`cables.py`](../examples/python/cables.py) |
| `pv-string` | a solar string stays below the inverter limit on the coldest day | [`pv_string.py`](../examples/python/pv_string.py) |
| `erlang` | enough lines: the share of blocked calls stays below a target | [`erlang.py`](../examples/python/erlang.py) |
| `clash` | the list of clashes of a building model is exactly right | [`clash.py`](../examples/python/clash.py) |
| `fibre` | an optical fibre link delivers enough light, with a margin | [`fibre.py`](../examples/python/fibre.py) |
| `joists` | each floor joist bends less than its limit | [`joists.py`](../examples/python/joists.py) |
| `reverberation` | a room's echo dies away fast enough (Sabine) | [`reverberation.py`](../examples/python/reverberation.py) |
| `vessel` | the wall of a thin tank or pipe is thick enough for its pressure | [`vessel.py`](../examples/python/vessel.py) |
| `retaining-wall` | a gravity retaining wall neither slides nor tips over | [`retaining_wall.py`](../examples/python/retaining_wall.py) |
| `crack` | a crack is too small to grow suddenly (fracture mechanics) | [`crack.py`](../examples/python/crack.py) |
| `bearing` | a rolling bearing survives its mix of loads | [`bearing.py`](../examples/python/bearing.py) |
| `weight-balance` | a loaded aircraft is within its mass and centre of gravity limits | [`weight_balance.py`](../examples/python/weight_balance.py) |
| `hazard` | the hazard index of several chemicals at a site is at most 1 | [`hazard.py`](../examples/python/hazard.py) |
| `parcel-area` | the area of a land parcel is exactly the one claimed | [`parcel_area.py`](../examples/python/parcel_area.py) |
| `ald` | enough deposition cycles to reach a film thickness | [`ald.py`](../examples/python/ald.py) |
| `irrigation` | the water applied plus the rain covers the need of a crop | [`irrigation.py`](../examples/python/irrigation.py) |
| `aeration` | a tank supplies enough oxygen to its microbes | [`aeration.py`](../examples/python/aeration.py) |
| `remediation` | a decaying pollutant falls below a target by a given time | [`remediation.py`](../examples/python/remediation.py) |
| `following` | a car behind stops before the car in front does | [`following.py`](../examples/python/following.py) |
| `ramp` | a ramp is no steeper than allowed | [`ramp.py`](../examples/python/ramp.py) |
| `capacity` | every item carries its demand | [`capacity.py`](../examples/python/capacity.py) |
| `draught` | a ship stays within its largest draught in less dense water | [`draught.py`](../examples/python/draught.py) |
| `loan` | equal payments repay a loan in time | [`loan.py`](../examples/python/loan.py) |
| `traverse` | the corrected legs of a traverse follow the Bowditch rule, so the traverse closes | [`traverse.py`](../examples/python/traverse.py) |
| `runoff` | the area-weighted runoff coefficient of a site is at most a limit | [`runoff.py`](../examples/python/runoff.py) |
| `compost` | the C:N ratio of a compost mix lies in a target range | [`compost.py`](../examples/python/compost.py) |
| `conveyor` | a belt conveyor carries at least the required mass flow | [`conveyor.py`](../examples/python/conveyor.py) |
| `torsion-box` | the shear stress in a closed thin-walled section under torque is within an allowed stress | [`torsion_box.py`](../examples/python/torsion_box.py) |
| `pcr` | a PCR run gives at least a target number of copies | [`pcr.py`](../examples/python/pcr.py) |
| `bragg` | every layer of a mirror is a quarter-wave layer | [`bragg.py`](../examples/python/bragg.py) |
| `sprayer` | a sprayer applies no more than the largest rate allowed | [`sprayer.py`](../examples/python/sprayer.py) |
| `stall` | a speed is above the stall speed | [`stall.py`](../examples/python/stall.py) |
| `sterilization` | a number of decimal reductions leaves at most a target number of survivors | [`sterilization.py`](../examples/python/sterilization.py) |
| `deadweight` | a cargo fits within the deadweight of a ship | [`deadweight.py`](../examples/python/deadweight.py) |
| `grade` | a vehicle can climb a grade | [`grade.py`](../examples/python/grade.py) |
| `biogas` | a digester feed gives at least the energy needed | [`biogas.py`](../examples/python/biogas.py) |
| `contour` | the height of a point between two surveyed points is the interpolated one | [`contour.py`](../examples/python/contour.py) |
| `break-even` | a planned quantity makes no loss | [`break_even.py`](../examples/python/break_even.py) |
| `scaffold` | oxygen reaches every cell of a scaffold fed from one face | [`scaffold.py`](../examples/python/scaffold.py) |
| `thermal-shock` | a restrained plate survives a sudden temperature change | [`thermal_shock.py`](../examples/python/thermal_shock.py) |
| `motion-profile` | a trapezoidal move covers a distance within a time limit | [`motion_profile.py`](../examples/python/motion_profile.py) |
| `divider` | the output of a voltage divider stays in a window for every resistor value within tolerance | [`divider.py`](../examples/python/divider.py) |
| `recycling` | several waste streams together reach a recycling target | [`recycling.py`](../examples/python/recycling.py) |
| `risk-reserve` | a reserve covers the expected cost of the risks of a project | [`risk_reserve.py`](../examples/python/risk_reserve.py) |
| `landauer` | a nanoscale conductor conducts at least a required conductance | [`landauer.py`](../examples/python/landauer.py) |
| `linear-system` | the floating-point answer of a linear model is close to the exact one, and within limits | [`linear_system.py`](../examples/python/linear_system.py) |
| `sparse-system` | the same for a large sparse model (a heated plate with 900 unknowns; 10,000 with `--large 100`) | [`sparse_system_plate.py`](../examples/python/sparse_system_plate.py) |
| `polygon-section` | the exact area, centroid and second moments (and section moduli) of a cross-section bounded by polygons, with holes; the rings are simple, apart, and the holes inside | [`polygon_section.py`](../examples/python/polygon_section.py) |
| `plastic-collapse` | a ductile structure carries a required load factor, with its collapse factor bracketed | [`plastic_collapse.py`](../examples/python/plastic_collapse.py) |
| `lp-optimal` | a plan is the cheapest within a gap, among all plans that meet the constraints | [`lp_optimal.py`](../examples/python/lp_optimal.py) |
| `combinations` | a linear structure holds under every combination of its actions | [`combinations.py`](../examples/python/combinations.py) |
| `robust` | a design formula stays within limits for every value of its inputs in their ranges | [`robust.py`](../examples/python/robust.py) |
| `potential-network` | the potentials and flows of a network (electric, thermal, groundwater) found by a solver are within limits | [`potential_network.py`](../examples/python/potential_network.py) |
| `buckling` | a structure is stable for every load factor up to a given value | [`buckling.py`](../examples/python/buckling.py) |
| `root` | an equation has a solution in a given range, for every value of the other inputs | [`root.py`](../examples/python/root.py) |
| `equations` | a system of equations has exactly one solution in a box, for every value of its parameters | [`equations_reservoirs.py`](../examples/python/equations_reservoirs.py) |
| `fault-tree` | the probability of a system failure is at most a limit, from ranges for its basic events | [`fault_tree_cooling.py`](../examples/python/fault_tree_cooling.py) |
| `design-code` | demand at most capacity in every check of a cited law or standard, for every input in range (the copy of the rule needs review) | [`design_code_gas_pipe.py`](../examples/python/design_code_gas_pipe.py) |
| `bar-error` | a finite element solution on a bar is within a bound of every exact solution, at every point | [`bar_error_heated_rod.py`](../examples/python/bar_error_heated_rod.py) |
| `plate-error` | the energy of the error of a finite element solution on a rectangular plate is at most `tol²` | [`plate_error_heat.py`](../examples/python/plate_error_heat.py) |
| `mode-frequencies` | each natural frequency, by its number, lies in a given range; a computed mode shape matches the true one (MAC) | [`mode_frequencies_frame.py`](../examples/python/mode_frequencies_frame.py) |
| `frequency-bands` | every natural frequency of a structure is above a limit and outside given bands | [`frequency_bands_frame.py`](../examples/python/frequency_bands_frame.py) |
| `trajectory` | every true solution of a differential equation stays near a solver's path and within limits | [`trajectory_tank.py`](../examples/python/trajectory_tank.py) |
| `steam-generator` | enough heat is transferred; **refused outside the tests** | [`nuclear_plant.py`](../examples/python/nuclear_plant.py) |
| `containment` | pressure within the design one; **refused outside the tests** | [`nuclear_plant.py`](../examples/python/nuclear_plant.py) |
| `nuclear-steel` | a steel respects the rule of a country (France so far) | [`nuclear_plant.py`](../examples/python/nuclear_plant.py) |
| `main-circuit` | a main circuit in service respects the rule of a country (France so far) | [`nuclear_plant.py`](../examples/python/nuclear_plant.py) |
| `worker-dose` | monthly doses respect the dose limits for workers of a chosen country (France so far) | [`worker_dose.py`](../examples/python/worker_dose.py) |
| `cash-flow` | exact NPV; IRR in a bracket (unique for conventional cash flows) | [`cash_flow.py`](../examples/python/cash_flow.py) |
| `pipe-network` | a water network state: continuity exact, energy within a tolerance | [`pipe_network.py`](../examples/python/pipe_network.py) |

Interface: write JSON ([format](../docs/certificate-format.md), JSON Schemas for
[equilibrium](../schemas/truss-certificate.schema.json),
[design](../schemas/truss-design.schema.json),
[stability](../schemas/truss-stability.schema.json) and
[Lyapunov](../schemas/dlti-lyapunov.schema.json),
[switched Lyapunov](../schemas/dlti-switched-lyapunov.schema.json),
[dwell time](../schemas/dlti-dwell-time.schema.json),
[bounded-real](../schemas/dlti-bounded-real.schema.json),
[continuous bounded-real](../schemas/ctlti-bounded-real.schema.json),
[H₂](../schemas/dlti-h2.schema.json), [continuous H₂](../schemas/ctlti-h2.schema.json),
[optimal control](../schemas/dlti-lqr.schema.json),
[servo](../schemas/servo-tracking.schema.json),
[small gain](../schemas/dlti-small-gain.schema.json),
[feedback linearization](../schemas/feedback-linearization.schema.json),
[sliding mode](../schemas/sliding-mode.schema.json),
[passivity](../schemas/dlti-passivity.schema.json),
[continuous passivity](../schemas/ctlti-passivity.schema.json),
[invariant ellipsoid](../schemas/dlti-invariant-ellipsoid.schema.json),
[continuous invariant ellipsoid](../schemas/ctlti-invariant-ellipsoid.schema.json),
[switched invariant ellipsoid](../schemas/dlti-switched-invariant-ellipsoid.schema.json),
[dwell time with disturbances](../schemas/dlti-dwell-time-disturbance.schema.json),
[continuous-time Lyapunov](../schemas/ctlti-lyapunov.schema.json),
[pipe network](../schemas/pipe-network.schema.json),
[DC power flow](../schemas/dc-power-flow.schema.json),
[natural frequency](../schemas/vibration-frequency.schema.json),
[forced vibration](../schemas/forced-vibration.schema.json),
[vibration decay](../schemas/vibration-decay.schema.json),
[static equilibrium](../schemas/static-equilibrium.schema.json),
[multiplication factor](../schemas/k-eff-bounds.schema.json),
[validation](../schemas/k-eff-validation.schema.json),
[core cooling](../schemas/core-cooling.schema.json),
[beam](../schemas/beam.schema.json),
[plane frame](../schemas/frame.schema.json),
[circuit](../schemas/circuit.schema.json),
[fatigue](../schemas/fatigue.schema.json),
[ac-grid](../schemas/ac-grid.schema.json),
[spring](../schemas/spring.schema.json),
[joint-group](../schemas/joint-group.schema.json),
[pid](../schemas/pid.schema.json),
[chemical equilibrium](../schemas/chemical-equilibrium.schema.json),
[column](../schemas/column.schema.json),
[boiler](../schemas/boiler.schema.json),
[turbine](../schemas/turbine.schema.json),
[wet-steam](../schemas/wet-steam.schema.json),
[wet-turbine](../schemas/wet-turbine.schema.json),
[water](../schemas/water.schema.json),
[bill](../schemas/bill.schema.json),
[cables](../schemas/cables.schema.json),
[pv-string](../schemas/pv-string.schema.json),
[erlang](../schemas/erlang.schema.json),
[clash](../schemas/clash.schema.json),
[root](../schemas/root.schema.json),
[trajectory](../schemas/trajectory.schema.json),
[buckling](../schemas/buckling.schema.json),
[potential-network](../schemas/potential-network.schema.json),
[robust](../schemas/robust.schema.json),
[combinations](../schemas/combinations.schema.json),
[linear-system](../schemas/linear-system.schema.json),
[sparse-system](../schemas/sparse-system.schema.json),
[plastic-collapse](../schemas/plastic-collapse.schema.json),
[space-frame](../schemas/space-frame.schema.json),
[polygon-section](../schemas/polygon-section.schema.json),
[lp-optimal](../schemas/lp-optimal.schema.json),
[sprayer](../schemas/sprayer.schema.json),
[stall](../schemas/stall.schema.json),
[sterilization](../schemas/sterilization.schema.json),
[deadweight](../schemas/deadweight.schema.json),
[grade](../schemas/grade.schema.json),
[biogas](../schemas/biogas.schema.json),
[contour](../schemas/contour.schema.json),
[break-even](../schemas/break-even.schema.json),
[scaffold](../schemas/scaffold.schema.json),
[thermal-shock](../schemas/thermal-shock.schema.json),
[motion-profile](../schemas/motion-profile.schema.json),
[divider](../schemas/divider.schema.json),
[recycling](../schemas/recycling.schema.json),
[contingency](../schemas/risk-reserve.schema.json),
[landauer](../schemas/landauer.schema.json),
[traverse](../schemas/traverse.schema.json),
[runoff](../schemas/runoff.schema.json),
[compost](../schemas/compost.schema.json),
[conveyor](../schemas/conveyor.schema.json),
[torsion-box](../schemas/torsion-box.schema.json),
[pcr](../schemas/pcr.schema.json),
[bragg](../schemas/bragg.schema.json),
[following](../schemas/following.schema.json),
[ramp](../schemas/ramp.schema.json),
[capacity](../schemas/capacity.schema.json),
[draught](../schemas/draught.schema.json),
[loan](../schemas/loan.schema.json),
[weight-balance](../schemas/weight-balance.schema.json),
[hazard](../schemas/hazard.schema.json),
[parcel-area](../schemas/parcel-area.schema.json),
[ald](../schemas/ald.schema.json),
[irrigation](../schemas/irrigation.schema.json),
[aeration](../schemas/aeration.schema.json),
[remediation](../schemas/remediation.schema.json),
[crack](../schemas/crack.schema.json),
[bearing](../schemas/bearing.schema.json),
[fibre](../schemas/fibre.schema.json),
[joists](../schemas/joists.schema.json),
[reverberation](../schemas/reverberation.schema.json),
[vessel](../schemas/vessel.schema.json),
[retaining-wall](../schemas/retaining-wall.schema.json),
[braking](../schemas/braking.schema.json),
[route](../schemas/route.schema.json),
[risk](../schemas/risk.schema.json),
[cable](../schemas/cable.schema.json), [storeys](../schemas/storeys.schema.json),
[logic](../schemas/logic.schema.json), [amplifier](../schemas/amplifier.schema.json),
[queue](../schemas/queue.schema.json), [sampling](../schemas/sampling.schema.json),
[dosing](../schemas/dosing.schema.json), [tolerance](../schemas/tolerance.schema.json),
[concrete section](../schemas/concrete-section.schema.json), [rc-interaction](../schemas/rc-interaction.schema.json), [modal-combination](../schemas/modal-combination.schema.json), [formula-cases](../schemas/formula-cases.schema.json), [schedule](../schemas/schedule.schema.json),
[floating](../schemas/floating.schema.json), [drift](../schemas/drift.schema.json), [footing](../schemas/footing.schema.json),
[heat loss](../schemas/heat-loss.schema.json), [flash](../schemas/flash.schema.json),
[storage](../schemas/storage.schema.json), [pipe loss](../schemas/pipe-loss.schema.json),
[pump](../schemas/pump.schema.json),
[heat exchanger](../schemas/heat-exchanger.schema.json),
[steam generator](../schemas/steam-generator.schema.json),
[containment](../schemas/containment.schema.json),
[nuclear steel](../schemas/nuclear-steel.schema.json),
[main circuit](../schemas/main-circuit.schema.json),
[worker dose](../schemas/worker-dose.schema.json),
[cash flow](../schemas/cash-flow.schema.json)), run
`scripts/englib-check [--json] FILE...`, read the exit status
(`0` verified, `1` rejected, `2` error).
