# Certificate formats

Englib reads 185 kinds of certificates, told apart by the `kind` field.

**Schemas.** Every kind has a JSON Schema, published on the website at
`https://englib-community.github.io/Englib/schemas/<kind>.schema.json` (the file names are in
[`schemas/`](../schemas/)). One combined schema covers every kind:
[`englib-certificate.schema.json`](../schemas/englib-certificate.schema.json). It reads `kind` and
applies the matching schema; a certificate without `kind` is a truss-equilibrium one. A producer
can use it to catch a malformed certificate before running the checker. A schema checks only the
shape (field names, types, sizes). Whether the claim is true is decided by the Lean checker.
Definitions shared by several kinds (an exact fraction `rat`, `vector`, `matrix`, `exponents`, a
polynomial `poly`) are written once, in
[`common.schema.json`](../schemas/common.schema.json), and referred to as
`common.schema.json#/$defs/<name>`; a validator resolves these references like the combined
schema's.

The kinds:

| `kind` | Claims | Section |
|---|---|---|
| `"truss-equilibrium"` (or absent) | a given state is in static equilibrium | [Chemical equilibrium certificates](#chemical-equilibrium-certificates) |
| `"truss-design"` | equilibrium, plus member strength and a named buckling law | [Design certificates](#design-certificates) |
| `"truss-stability"` | the truss carries every load (or is a mechanism) | [Stability certificates](#stability-certificates) |
| `"dlti-lyapunov"` | `x[k+1] = A x[k]` is exponentially stable | [Lyapunov certificates](#lyapunov-certificates) |
| `"dlti-switched-lyapunov"` | `x[k+1] = A_{s(k)} x[k]` is stable for every switching sequence | [Switched systems](#switched-systems-dlti-switched-lyapunov) |
| `"dlti-dwell-time"` | `x[k+1] = A_{s(k)} x[k]` is stable when switches are at least `τ` steps apart | [Dwell time](#dwell-time-dlti-dwell-time) |
| `"dlti-dwell-time-disturbance"` | `x[k+1] = A_{s(k)} x + B_{s(k)} w` stays bounded when switches are at least `τ` steps apart and `|w|² ≤ μ` | [Dwell time](#dwell-time-dlti-dwell-time) |
| `"dlti-bounded-real"` | the energy gain (`H∞`) from `w` to `z` is at most `γ` | [Energy gain](#energy-gain-dlti-bounded-real) |
| `"ctlti-bounded-real"` | the same in continuous time | [Energy gain](#energy-gain-dlti-bounded-real) |
| `"dlti-h2"`, `"ctlti-h2"` | the squared `H₂` norm is at most `ν` | [`H₂` norm](#h2-norm-dlti-h2-ctlti-h2) |
| `"dlti-passivity"`, `"ctlti-passivity"` | the system cannot create energy (passive, with excesses `ν`, `ρ`) | [Passivity](#passivity-dlti-passivity-ctlti-passivity) |
| `"dlti-invariant-ellipsoid"`, `"ctlti-invariant-ellipsoid"` | a region of starting states that the closed loop never leaves under bounded disturbances, with every command and state within its limits there | [Invariant ellipsoids](#invariant-ellipsoids-dlti-invariant-ellipsoid-ctlti-invariant-ellipsoid) |
| `"dlti-switched-invariant-ellipsoid"` | the same for a closed loop that changes among several modes at every step | [Invariant ellipsoids](#invariant-ellipsoids-dlti-invariant-ellipsoid-ctlti-invariant-ellipsoid) |
| `"dlti-sector"` | `x[k+1] = A x + B φ`, `y = C x`, is stable for every nonlinearity `φ` in the sectors (saturation, dead zone, uncertain gain) | [Sector nonlinearities](#sector-nonlinearities-dlti-sector) |
| `"ctlti-sector"` | the same in continuous time, `ẋ = A x + B φ(t)` | [Sector nonlinearities](#sector-nonlinearities-dlti-sector) |
| `"sos-lyapunov"` | a polynomial system `ẋ = f(x)` has a polynomial Lyapunov function: every state bounded, or decaying | [Polynomial systems](#polynomial-systems-sums-of-squares-sos-lyapunov) |
| `"sos-region"` | a polynomial system is stable inside a region `V(x) < c` (region of attraction) | [Regions of attraction](#regions-of-attraction-sos-region) |
| `"dt-sos-lyapunov"` | a polynomial map `x[k+1] = f(x[k])` is stable, globally or in a region | [Polynomial maps](#polynomial-maps-in-discrete-time-dt-sos-lyapunov) |
| `"ctlti-popov"` | `ẋ = A x + B f(C x)` is stable for every fixed continuous `f` in the sectors `[0, k]` (Popov criterion) | [Sector nonlinearities](#sector-nonlinearities-dlti-sector) |
| `"ctlti-lyapunov"` | `ẋ = A x` is exponentially stable | [Continuous time](#continuous-time-ctlti-lyapunov) |
| `"dc-power-flow"` | a DC power flow solution with every line within its limit (optionally N−1 secure) | [DC power flow certificates](#dc-power-flow-certificates) |
| `"vibration-frequency"` | every natural frequency is at least a bound | [Natural-frequency certificates](#natural-frequency-certificates) |
| `"vibration-decay"` | every free vibration decays at least like `e^{−αt}` | [Vibration-decay certificates](#vibration-decay-certificates) |
| `"forced-vibration"` | the steady-state response to a harmonic load stays within amplitude limits | [Forced-vibration certificates](#forced-vibration-certificates) |
| `"static-equilibrium"` | applied loads and reactions balance (3D, within tolerances) | [Static-equilibrium certificates](#static-equilibrium-certificates) |
| `"k-eff-bounds"` | the multiplication factor of a discrete reactor model lies in a bracket | [Multiplication factor certificates](#multiplication-factor-certificates) |
| `"k-eff-validation"` | a calculation is subcritical, inside the range of its benchmarks | [Validation certificates](#validation-certificates) |
| `"core-cooling"` | accident results respect the criteria of a country | [Core cooling certificates](#core-cooling-certificates) |
| `"beam"` | bending stress and deflection stay within limits | [Beam certificates](#beam-certificates) |
| `"frame"` | a plane frame is in equilibrium and its members are strong enough | [Frame certificates](#frame-certificates) |
| `"pump"` | flow, suction and motor of a pump, inside the range of the tests | [Pump certificates](#pump-certificates) |
| `"heat-exchanger"` | enough heat passes between two streams, inside the range of the tests | [Heat exchanger certificates](#heat-exchanger-certificates) |
| `"circuit"` | currents and voltages of a linear circuit stay within limits | [Circuit certificates](#circuit-certificates) |
| `"fatigue"` | the damage of repeated loads is within a limit, inside the range of the tests | [Fatigue certificates](#fatigue-certificates) |
| `"pipe-loss"` | the head loss of a pipe is within a limit, inside the range of the tests | [Pipe loss certificates](#pipe-loss-certificates) |
| `"drift"` | a controlled machine never goes beyond its limits | [Drift certificates](#drift-certificates) |
| `"footing"` | pressure and settlement of a footing within limits | [Footing certificates](#footing-certificates) |
| `"heat-loss"` | the heating of a building is strong enough | [Heat loss certificates](#heat-loss-certificates) |
| `"flash"` | the share of vapour of a mixture lies in a bracket | [Flash certificates](#flash-certificates) |
| `"storage"` | solar panels and a battery meet a demand | [Storage certificates](#storage-certificates) |
| `"tolerance"` | a weighted sum of parts with tolerances stays within limits | [Tolerance certificates](#tolerance-certificates) |
| `"concrete-section"` | a reinforced concrete section carries a moment and its steel yields first (no standard is checked) | [Concrete section certificates](#concrete-section-certificates) |
| `"schedule"` | a plan is possible and no plan is shorter | [Schedule certificates](#schedule-certificates) |
| `"floating"` | a box-shaped barge comes back after a tilt | [Floating certificates](#floating-certificates) |
| `"cable"` | a cable carries a uniform load and does not sag too much | [Cable certificates](#cable-certificates) |
| `"storeys"` | a building pushed sideways by given forces is strong and stiff enough (no standard is checked) | [Storeys certificates](#storeys-certificates) |
| `"logic"` | two circuits of NAND gates give the same outputs | [Logic certificates](#logic-certificates) |
| `"amplifier"` | the gain of an amplifier with feedback stays within limits | [Amplifier certificates](#amplifier-certificates) |
| `"queue"` | a waiting line with few places loses few customers | [Queue certificates](#queue-certificates) |
| `"sampling"` | both risks of a sampling plan are small | [Sampling certificates](#sampling-certificates) |
| `"dosing"` | repeated doses stay between two concentrations (not medical advice) | [Dosing certificates](#dosing-certificates) |
| `"ac-grid"` | a grid in alternating current gives the powers asked, within its limits | [AC grid certificates](#ac-grid-certificates) |
| `"spring"` | the stress of a coil spring is allowed and its coils do not touch | [Spring certificates](#spring-certificates) |
| `"joint-group"` | a group of bolts or welds carries its load (no standard is checked) | [Joint group certificates](#joint-group-certificates) |
| `"pid"` | a controller with three actions keeps a mass stable | [PID certificates](#pid-certificates) |
| `"chemical-equilibrium"` | a chemical reaction stops inside a bracket | [Chemical equilibrium certificates](#chemical-equilibrium-certificates) |
| `"column"` | a distillation column has enough ideal stages | [Column certificates](#column-certificates) |
| `"braking"` | a car stops within a free distance | [Braking certificates](#braking-certificates) |
| `"route"` | no route between two places is shorter | [Route certificates](#route-certificates) |
| `"risk"` | the chance of an accident is below a limit | [Risk certificates](#risk-certificates) |
| `"requirements"` | every requirement is shown by passing evidence, or split into requirements that are | [Requirements certificates](#requirements-certificates) |
| `"logic-levels"` | each chip input reads the output driving it right, and is never overdriven | [Logic-level certificates](#logic-level-certificates) |
| `"tool-room"` | a tool fits over each bolt: no obstacle in the way, enough height | [Tool-room certificates](#tool-room-certificates) |
| `"spanner-swing"` | an open-end spanner can swing around each bolt without touching anything | [Spanner-swing certificates](#spanner-swing-certificates) |
| `"controllability"` | the inputs can steer every state; the sensors can see every state | [Controllability certificates](#controllability-certificates) |
| `"assembly"` | an assembly order exists; what must come off to reach a part | [Assembly certificates](#assembly-certificates) |
| `"tools"` | a toolkit turns every fastener, with few different tools | [Toolkit certificates](#toolkit-certificates) |
| `"availability"` | a system works at least a target share of the time | [Availability certificates](#availability-certificates) |
| `"spares"` | the stocks of spare parts last a period, with the chance asked for | [Spares certificates](#spares-certificates) |
| `"fit"` | a hole-and-shaft fit (`H7/g6`) gives the gap or overlap the design needs | [Fit certificates](#fit-certificates) |
| `"radioactive-decay"` | after a wait, radioactive substances are below a limit | [Radioactive-decay certificates](#radioactive-decay-certificates) |
| `"end-of-life"` | enough of a product's mass is reused or recycled | [End-of-life certificates](#end-of-life-certificates) |
| `"lifts"` | each crane lift is within the crane's load chart | [Lift certificates](#lift-certificates) |
| `"machines"` | each part is within what its machine can do | [Machine certificates](#machine-certificates) |
| `"mix-ups"` | no part fits another's place, none goes in the wrong way round | [Mix-up certificates](#mix-up-certificates) |
| `"trade-off"` | no option beats the chosen one on every point | [Trade-off certificates](#trade-off-certificates) |
| `"single-points"` | names every single point of failure in a network, exactly | [Single-point certificates](#single-point-certificates) |
| `"calibration-chain"` | each step of a calibration chain is within its limit | [Calibration-chain certificates](#calibration-chain-certificates) |
| `"uncertainty-budget"` | the uncertainty of a measurement is within what it needs | [Uncertainty-budget certificates](#uncertainty-budget-certificates) |
| `"bolts"` | standard bolts, named as sold (M12, class 8.8), hold a pull | [Bolt certificates](#bolt-certificates) |
| `"testability"` | every fault is seen by at least one test | [Testability certificates](#testability-certificates) |
| `"fault-spread"` | no fault can reach a hazard, given what affects what and the barriers | [Fault-spread certificates](#fault-spread-certificates) |
| `"operating-range"` | every part is rated for the conditions of the place where it is used | [Operating-range certificates](#operating-range-certificates) |
| `"derating"` | every part stays within its derated rating; parts no longer made are flagged | [Derating certificates](#derating-certificates) |
| `"fmea"` | a table of failure modes is complete and every serious mode has an action | [FMEA certificates](#fmea-certificates) |
| `"budget"` | mass, power or cost adds up within every allocation of a tree of subsystems | [Budget certificates](#budget-certificates) |
| `"bill"` | a bill of quantities stays within a budget | [Bill certificates](#bill-certificates) |
| `"water"` | a water or steam state agrees with IAPWS-IF97, inside its range | [Water certificates](#water-certificates) |
| `"boiler"` | a heat power turns a steam flow of feed water into steam (IAPWS-IF97 values) | [Boiler and turbine certificates](#boiler-and-turbine-certificates) |
| `"turbine"` | a steam flow through a turbine gives a shaft power (IAPWS-IF97 values) | [Boiler and turbine certificates](#boiler-and-turbine-certificates) |
| `"wet-steam"` | the enthalpy of wet steam (IAPWS-IF97 on the saturation line) | [Wet steam certificates](#wet-steam-certificates) |
| `"wet-turbine"` | a steam flow through a turbine with a wet outlet gives a shaft power | [Wet steam certificates](#wet-steam-certificates) |
| `"cables"` | every circuit stays within its voltage-drop limit | [Cable certificates](#cable-certificates) |
| `"pv-string"` | a solar string stays below the inverter limit on the coldest day | [Solar string certificates](#solar-string-certificates) |
| `"erlang"` | enough lines: the share of blocked calls stays below a target | [Erlang certificates](#erlang-certificates) |
| `"clash"` | the list of clashes of a building model is exactly right | [Clash certificates](#clash-certificates) |
| `"fibre"` | an optical fibre link delivers enough light, with a margin | [Fibre certificates](#fibre-certificates) |
| `"joists"` | each floor joist bends less than its limit | [Joist certificates](#joist-certificates) |
| `"reverberation"` | a room's echo dies away fast enough (Sabine) | [Reverberation certificates](#reverberation-certificates) |
| `"vessel"` | the wall of a thin tank or pipe is thick enough for its pressure | [Vessel certificates](#vessel-certificates) |
| `"retaining-wall"` | a gravity retaining wall neither slides nor tips over | [Retaining wall certificates](#retaining-wall-certificates) |
| `"crack"` | a crack is too small to grow suddenly (fracture mechanics) | [Crack certificates](#crack-certificates) |
| `"bearing"` | a rolling bearing survives its mix of loads | [Bearing certificates](#bearing-certificates) |
| `"weight-balance"` | a loaded aircraft is within its mass and centre of gravity limits | [Weight and balance certificates](#weight-and-balance-certificates) |
| `"hazard"` | the hazard index of several chemicals at a site is at most 1 | [Hazard certificates](#hazard-certificates) |
| `"parcel-area"` | the area of a land parcel is exactly the one claimed | [Parcel area certificates](#parcel-area-certificates) |
| `"ald"` | enough deposition cycles to reach a film thickness | [ALD certificates](#ald-certificates) |
| `"irrigation"` | the water applied plus the rain covers the need of a crop | [Irrigation certificates](#irrigation-certificates) |
| `"aeration"` | a tank supplies enough oxygen to its microbes | [Aeration certificates](#aeration-certificates) |
| `"remediation"` | a decaying pollutant falls below a target by a given time | [Remediation certificates](#remediation-certificates) |
| `"following"` | a car behind stops before the car in front does | [Following certificates](#following-certificates) |
| `"ramp"` | a ramp is no steeper than allowed | [Ramp certificates](#ramp-certificates) |
| `"capacity"` | every item carries its demand | [Capacity certificates](#capacity-certificates) |
| `"draught"` | a ship stays within its largest draught in less dense water | [Draught certificates](#draught-certificates) |
| `"loan"` | equal payments repay a loan in time | [Loan certificates](#loan-certificates) |
| `"traverse"` | the corrected legs of a traverse follow the Bowditch rule, so the traverse closes | [Traverse certificates](#traverse-certificates) |
| `"runoff"` | the area-weighted runoff coefficient of a site is at most a limit | [Runoff certificates](#runoff-certificates) |
| `"compost"` | the C:N ratio of a compost mix lies in a target range | [Compost certificates](#compost-certificates) |
| `"conveyor"` | a belt conveyor carries at least the required mass flow | [Conveyor certificates](#conveyor-certificates) |
| `"torsion-box"` | the shear stress in a closed thin-walled section under torque is within an allowed stress | [Torsion box certificates](#torsion-box-certificates) |
| `"pcr"` | a PCR run gives at least a target number of copies | [PCR certificates](#pcr-certificates) |
| `"bragg"` | every layer of a mirror is a quarter-wave layer | [Bragg mirror certificates](#bragg-mirror-certificates) |
| `"sprayer"` | a sprayer applies no more than the largest rate allowed | [Sprayer certificates](#sprayer-certificates) |
| `"stall"` | a speed is above the stall speed | [Stall certificates](#stall-certificates) |
| `"sterilization"` | a number of decimal reductions leaves at most a target number of survivors | [Sterilization certificates](#sterilization-certificates) |
| `"deadweight"` | a cargo fits within the deadweight of a ship | [Deadweight certificates](#deadweight-certificates) |
| `"grade"` | a vehicle can climb a grade | [Grade certificates](#grade-certificates) |
| `"biogas"` | a digester feed gives at least the energy needed | [Biogas certificates](#biogas-certificates) |
| `"contour"` | the height of a point between two surveyed points is the interpolated one | [Contour certificates](#contour-certificates) |
| `"break-even"` | a planned quantity makes no loss | [Break-even certificates](#break-even-certificates) |
| `"scaffold"` | oxygen reaches every cell of a scaffold fed from one face | [Scaffold certificates](#scaffold-certificates) |
| `"thermal-shock"` | a restrained plate survives a sudden temperature change | [Thermal shock certificates](#thermal-shock-certificates) |
| `"motion-profile"` | a trapezoidal move covers a distance within a time limit | [Motion profile certificates](#motion-profile-certificates) |
| `"divider"` | the output of a voltage divider stays in a window for every resistor value within tolerance | [Divider certificates](#divider-certificates) |
| `"recycling"` | several waste streams together reach a recycling target | [Recycling certificates](#recycling-certificates) |
| `"risk-reserve"` | a reserve covers the expected cost of the risks of a project | [Risk reserve certificates](#risk-reserve-certificates) |
| `"landauer"` | a nanoscale conductor conducts at least a required conductance | [Landauer certificates](#landauer-certificates) |
| `"linear-system"` | the floating-point answer of a linear model is close to the exact one, and within limits | [Linear system certificates](#linear-system-certificates) |
| `"sparse-system"` | the same for a large sparse symmetric model (finite elements, networks), with a rounded Cholesky factor | [Sparse system certificates](#sparse-system-certificates) |
| `"plastic-collapse"` | a ductile structure carries a required load factor, with its collapse factor bracketed | [Plastic collapse certificates](#plastic-collapse-certificates) |
| `"lp-optimal"` | a plan is the cheapest within a gap, among all plans that meet the constraints | [Optimal plan certificates](#optimal-plan-certificates) |
| `"combinations"` | a linear structure holds under every combination of its actions | [Load combination certificates](#load-combination-certificates) |
| `"robust"` | a design formula stays within limits for every value of its inputs in their ranges | [Robust check certificates](#robust-check-certificates) |
| `"potential-network"` | the potentials and flows of a network (electric, thermal, groundwater) found by a solver are within limits | [Potential network certificates](#potential-network-certificates) |
| `"buckling"` | a structure is stable for every load factor up to a given value | [Buckling certificates](#buckling-certificates) |
| `"trajectory"` | every true solution of a differential equation stays near a solver's path and within limits | [Trajectory certificates](#trajectory-certificates) |
| `"root"` | an equation has a solution in a given range, for every value of the other inputs | [Root certificates](#root-certificates) |
| `"steam-generator"` | enough heat is transferred, inside the range of the tests | [Steam generator certificates](#steam-generator-certificates) |
| `"containment"` | the pressure stays within the design one, inside the range of the tests | [Containment certificates](#containment-certificates) |
| `"nuclear-steel"` | a steel respects the rule of a country | [Pressure equipment certificates](#pressure-equipment-certificates) |
| `"main-circuit"` | a main circuit in service respects the rule of a country | [Pressure equipment certificates](#pressure-equipment-certificates) |
| `"worker-dose"` | monthly doses respect the limits for workers of a chosen country | [Worker dose certificates](#worker-dose-certificates) |
| `"cash-flow"` | exact NPV; an IRR lies in a bracket (unique for conventional cash flows) | [Cash-flow certificates](#cash-flow-certificates) |
| `"pipe-network"` | a water network state satisfies continuity exactly and energy within a tolerance | [Pipe network certificates](#pipe-network-certificates) |

Any other `kind` is rejected.

# Advice: margins, sensitivity and fixes

Some checks compare one value with a limit: a stopping distance, a stress, a settlement. For
these, the checker also gives advice.

- **When the check passes**, it says how much room is left. Example: `stopping distance 40.6,
  limit 45 (9.77% to spare)`. Then, for each input alone, how far it can move before the
  limit is reached: `speed +7.15% (to 15)`. Then how much 1% more of each input changes the
  value: `speed +1.49%`. Inputs with a small effect matter less, so their tolerance can be
  relaxed.
- **When the check fails**, it gives the smallest change of one input that meets the limit:
  `Fix: speed at most 14.9 (-46.8%)`.

Each number is found by search, then computed again exactly at the value shown. It is advice,
not a proof: it holds at that value, with the other inputs unchanged. The engineer decides.

**Drift and ageing (`robust`).** An input may give a `drift`: how far its value may move over
the service life, either way, as a fraction (`1/50` = 2%). The checker widens that input's
range by it, so the proof covers the part when old as well as when new. The report names the
inputs with drift.

Kinds with room, sensitivity and fixes: `beam`, `braking`, `cable`, `deadweight`, `footing`,
`grade`, `pipe-loss`, `risk`, `scaffold`, `spring`, `sprayer`, `stall`, `thermal-shock`,
`torsion-box`. Kinds with a fix on failure: `bill`, `dosing`, `fatigue`, `hazard`, `landauer`,
`motion-profile`, `recycling`, `runoff`, `storeys` (and room left on a pass),
`weight-balance`. For `robust`, see its own margins, which are proved for whole input
ranges.

# Equilibrium certificates

A truss certificate is a JSON object that **claims** a static equilibrium
state of a pin-jointed truss. `scripts/englib-check` accepts it only if the
claim holds exactly. The machine-readable schema is
[`schemas/truss-certificate.schema.json`](../schemas/truss-certificate.schema.json);
the authoritative definition is `Englib/Cert/Civil/Truss/Equilibrium.lean`.

## Numbers

All numbers are exact rationals `{"num": <integer>, "den": <positive integer>}`.
Integers may be arbitrarily large. Fractions need not be in lowest terms.
**Floating-point values are not accepted**: convert them explicitly (see
`examples/python/Englib_truss_certificates.ipynb`).

## Fields

| Field | Type | Meaning |
|---|---|---|
| `dim` | integer `d` | spatial dimension (2 or 3 in practice; any `d` is accepted) |
| `coords` | `n × d` rationals | node coordinates; `n` = number of rows |
| `elements` | list of `{u, v, q}` | element between node indices `u`, `v` (0-based) with force density `q` |
| `loads` | `n × d` rationals | applied nodal loads `P` |
| `supports` | list of `{node, restrained}` | `restrained` has `d` booleans, at least one `true` |
| `reactions` | `n × d` rationals | support reactions `r` |

Units must be coherent (e.g. m, N, N/m) but are **not** recorded or checked
in v0.1.

## Model and sign conventions

Force density `q_e = N_e / L_e` (axial force over length), **positive in
tension**. Element `e = (u, v)` exerts on node `u` the force
`q_e (x_v − x_u)` and on node `v` the force `q_e (x_u − x_v)`.

## What is checked

A certificate is accepted iff all of the following hold:

1. `coords`, `loads`, `reactions` have `n` rows of exactly `d` entries; no
   zero denominators;
2. every element has `u, v < n` and `u ≠ v`;
3. no element joins two nodes with identical coordinates;
4. every support has `node < n`, `d` flags and at least one `true` flag;
5. there is at least one support, and every supported node belongs to some
   element;
6. reactions vanish on every unrestrained degree of freedom;
7. **nodal equilibrium** holds exactly at every node and in every direction:
   `Σ_e contrib_e(i) + P_i + r_i = 0`.

On acceptance Lean holds a proof of 6 and 7 (plus the proofs embedded in the
mesh and boundary objects for 2–5), and the library theorems give global
force balance and, for `d = 2`, global moment balance.

## Error messages

| Message | Cause |
|---|---|
| `coords: expected n rows, got m` / `...[i]: expected d entries` | shape |
| `...: zero denominator` | a `den` is 0 |
| `elements[j]: node k out of range` | index ≥ `n` |
| `elements[j]: endpoints coincide` | `u = v` |
| `mesh: some element has coincident endpoint coordinates` | zero-length element |
| `supports[j]: ...` | bad support |
| `boundary: no supports, or a supported node belongs to no element` | boundary |
| `reactions act on unrestrained DOFs` | admissibility |
| `nodal equilibrium fails` | equilibrium |

# Design certificates

A `truss-design` certificate is an equilibrium certificate (all fields
above, with `"kind": "truss-design"`) plus:

| Field | Type | Meaning |
|---|---|---|
| `members` | one object per element, in element order | `area` `A`, `allowableStress` `σ_allow`, `yieldStress` `σ_y`, `youngModulus` `E`, `secondMoment` `I` (about the buckling axis), all rationals `> 0` |
| `strengthLaw` | `{"name": "allowable-stress", "version": 1}` | the strength law |
| `bucklingLaw` | `{"name", "version"}` | `euler` 1 or `johnson-parabola` 1 |
| `bucklingFactor` | rational `γ > 0` | safety factor on the buckling load |
| `effectiveLengthFactor` | rational `k > 0` | effective length `k ℓ` (`1` for pinned ends) |
| `piSqLower` | rational `c > 0` | used in place of `π²`; at most the square of `3.14159265358979323846` |

All are required: a certificate without a named law is rejected.

Schema: [`schemas/truss-design.schema.json`](../schemas/truss-design.schema.json);
authoritative definitions: `Englib/Civil/Truss/Strength.lean`,
`Englib/Cert/Civil/Truss/Design.lean`.

**What is checked**, exactly over `ℚ`, after the equilibrium checks: for
every member with force density `q` and squared length `ℓ²`,

* strength: `q² ℓ² ≤ (A σ_allow)²`;
* buckling, if `q < 0`, with `T = k² ℓ²` and `N_y = A σ_y`:
  * `euler` 1: `γ² q² ℓ² T² ≤ (c E I)²`;
  * `johnson-parabola` 1: `N_y T ≤ 2 c E I` (range of the law) and
    `γ² q² ℓ² ≤ (N_y (1 − N_y T / (4 c E I)))²`.

**What it proves** (`Cert.VerifiedDesign.strength`, `.buckling`), over `ℝ`,
with the axial force `N = q · √ℓ²`:

* `|N| ≤ A σ_allow` for every member;
* for every member in compression, `|N|` is at most the capacity of the named
  law (`BucklingLaw.capacity`): `π² E I / (γ T)` for `euler` 1, and
  `N_y (1 − N_y T / (4 π² E I)) / γ` for `johnson-parabola` 1.

**Limits.** This compares forces with a formula. Whether the formula suits a
real member is an engineering decision: Euler's load overestimates short
members, and Johnson's formula is empirical. No law here is a design code.
Not covered: imperfections, local and lateral-torsional buckling, connections,
self-weight and bending, out-of-plane buckling, fatigue, dynamics. See
[DISCLAIMER.md](../DISCLAIMER.md).

**Error messages**: those of equilibrium certificates, then
`strengthLaw: unknown law …`, `bucklingLaw: unknown law …`,
`members: expected m entries …`, `members[j].<field> must be > 0`,
`<parameter> must be > 0`,
`members[j]: strength check fails (axial force exceeds area × allowableStress)`,
`members[j]: buckling check fails (law <name> version <v>: above its capacity or outside its range)`,
`piSqLower is not a certified lower bound of π²`.

`examples/python/truss_design.py` produces certificates
(`design_certificate`) for a steel Warren truss and prints floating-point
utilisations for information.

# Stability certificates

A stability certificate says whether a supported truss can carry **every**
nodal load (first-order statics of the pin-jointed model, exact coordinates).
Machine-readable schema:
[`schemas/truss-stability.schema.json`](../schemas/truss-stability.schema.json);
authoritative definition: `Englib/Cert/Civil/Truss/Stability.lean`.

### Fields

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"truss-stability"` | required |
| `dim`, `coords`, `supports` | as above | geometry and supports |
| `elements` | list of `{u, v}` | connectivity only (no force densities) |
| `rightInverse` | `(m + r) × (d·n)` rationals | **exactly one** of these three … |
| `mechanism` | `n × d` rationals | … |
| `assembly` | list of `n` steps | … |
| `base` | list of `d(d+1)/2` `{node, direction}` | optional, only with `assembly` |

Here `m` is the number of elements and `r` the number of distinct restrained
DOFs.

### The statics matrix

`S = [A | E]` has one row per DOF, numbered `node · d + direction`, and one
column per unknown: first the `m` force densities (element order), then the
reactions at the restrained DOFs **sorted by** `node · d + direction`. Column
`j < m` holds the forces of element `j = (u, v)` at unit force density
(`x_v − x_u` in the rows of `u`, `x_u − x_v` in the rows of `v`); a reaction
column is the unit vector of its DOF. Valid equilibrium states are exactly
the solutions of `S (q, r) = −P`.

### What is checked and what it proves

* **`rightInverse` `G`**: rows ordered like the columns of `S`, columns like
  the rows of `S`. Accepted iff `S · G = I` exactly. Proves that every load
  `P` is carried, by `q, r = G(−P)` (`Boundary.loadCarrying_of_submatrix`).
  If moreover `m + r = d·n`, the verdict is **determinate**: the equilibrium
  state is unique for every load (`Boundary.determinate_of_loadCarrying_of_count`;
  over a field, determinate ⇔ carries every load ∧ `m + r = d·n`). Otherwise
  the verdict is **stable** (stable and statically indeterminate, i.e. with
  redundancy).
* **`mechanism` `u`**: displacement of each node. Accepted iff `u ≠ 0`, `u`
  vanishes at every restrained DOF, and no element lengthens to first order:
  `⟨x_v − x_u, u_v − u_u⟩ = 0`. Proves (by virtual work) that some load cannot
  be carried at all (`Boundary.not_loadCarrying_of_mechanism`).

* **`assembly`**: one step per node, in placement order:
  `{"node": v, "constraints": [c₁, …, c_d]}` where each `c` is
  `{"element": j}` (a member joining `v` to a node placed **earlier**) or
  `{"direction": k}` (a fixed direction of `v`). The checker builds the
  `d × d` matrix of constraint directions of each node (member direction
  `x_w − x_v`, or the unit vector `e_k`), inverts it itself and checks the
  inverse exactly. Two variants:
  * **from the ground** (no `base`): fixed directions are restrained
    directions. Every node is then held by supports and earlier nodes, so no
    mechanism exists (`Boundary.eq_zero_of_assembly`).
  * **with a rigid base** (`base` present): for trusses held by their
    supports only as a whole, like a simply supported Warren truss. `base`
    lists `d(d+1)/2` directions (3 in the plane, 6 in space) on which the
    rigid motions (translations, and rotations `x_l e_k − x_k e_l` for
    `k < l`) are independent; fixed directions in the assembly are the base
    directions. The checker also verifies that the rigid motions stretch no
    member and that the supports stop every rigid motion (a left inverse of
    the `r × d(d+1)/2` matrix of rigid motions at the restrained directions).
    Then every displacement that stretches no member is a rigid motion
    (`Mesh.RigidBase.Valid.eq_combination`), and the supports stop it
    (`Boundary.eq_zero_of_rigidBase`).

  Either way the verdict is **stable** or, if `m + r = d·n`, **determinate**,
  as for `rightInverse`. The certificate has `d` small integers per node
  instead of `(m + r)·d·n` rationals, and checking it is cheap. Read
  backwards, the sequence is the method of joints. It is a sufficient
  condition only: some stable trusses have no assembly sequence (they need
  Henneberg's type-II step); use `rightInverse` for those.

The two outcomes exclude each other, and for exact rational data exactly one
certificate exists (both proved: `Boundary.loadCarrying_iff_no_mechanism`).
(of `rightInverse` and `mechanism`). Compute it with
`python/englib_cert` (`stability_certificate`), which uses
`G = Sᵀ(S Sᵀ)⁻¹` or a vector of the left null space of `S`;
`assembly_certificate` searches greedily for an assembly sequence, first from
the ground, then with a rigid base.

**Limits.** This is linear, small-displacement statics of an ideal
pin-jointed model. "Stable" says nothing about strength, buckling, large
displacements, or how close the truss is to a mechanism: a nearly
singular `S` still gets a valid (huge) `G`. See [DISCLAIMER.md](../DISCLAIMER.md).

### Error messages

| Message | Cause |
|---|---|
| `kind: expected "truss-stability"` | wrong kind |
| `give exactly one of rightInverse, mechanism, assembly` / `missing rightInverse, mechanism or assembly` | certificate field |
| `rightInverse: expected k rows ...` | shape (must be `(m + r) × (d·n)`) |
| `rightInverse: [A \| E] · G ≠ I (entry (…, …) is x, expected y)` | wrong inverse; first mismatch shown |
| `mechanism: displacement field is zero` | `u = 0` |
| `mechanism: moves a restrained DOF` | `u` not zero at a support |
| `mechanism: element j changes length` | `u` stretches element `j` |
| `assembly: expected n steps (one per node), got k` / `assembly step t: node v is placed twice` | every node must be placed exactly once |
| `assembly step t: expected d constraints, got k` / `…: give exactly one of element, direction` | step shape |
| `assembly step t (node v): the d constraints are not independent` | singular constraint matrix |
| `assembly step t (node v): constraint i is neither a member to a node placed earlier nor a restrained direction of node v` | inadmissible constraint (with `base`: "… nor a base direction") |
| `base: expected D directions (the number of rigid motions), got k` | `base` must have `d(d+1)/2` entries |
| `base: the rigid motions are not independent on the base directions` | badly chosen base |
| `supports: they do not stop every rigid motion (the truss can move as a whole)` | the supported truss is a mechanism |

Shape, mesh and support errors are as for equilibrium certificates.

# Lyapunov certificates

A Lyapunov certificate claims that the discrete-time linear system
`x[k+1] = A x[k]` is exponentially stable. Schema:
[`schemas/dlti-lyapunov.schema.json`](../schemas/dlti-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Discrete.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`.

### Fields

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-lyapunov"` | required |
| `A` | `n × n` rationals | system matrix (for a controller: the closed loop, e.g. `A − B K`) |
| `P` | `n × n` rationals | Lyapunov matrix, `V(x) = xᵀ P x` |
| `epsilon` | rational `ε` | must be `> 0` |
| `rho` | rational `ρ` | contraction rate, `0 ≤ ρ < 1` |
| `L1`, `D1` | `n × n`, `n` | `P − ε I = L1 · diag(D1) · L1ᵀ`, `D1 ≥ 0` |
| `L2`, `D2` | `n × n`, `n` | `ρ P − Aᵀ P A = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |
| `disturbance` | optional object | `{"bound": [δ₁, …, δₙ], "eta": η}`: disturbances `|w[k]ᵢ| ≤ δᵢ`, with `δᵢ ≥ 0`, `η > 0` and `(1 + η) ρ < 1` |

All identities are checked **exactly**. `P` need not be symmetric and `L1`,
`L2` need not be triangular: any factorisation with a nonnegative diagonal
proves semidefiniteness.

### What it proves

For every initial state `x₀`, with `x_k = Aᵏ x₀` and `V(x) = xᵀ P x`:

* `V(x_k) ≤ ρᵏ V(x₀)` (`LyapunovCert.Valid.decay`);
* `(x_k)ᵢ² ≤ ρᵏ V(x₀) / ε` for every component `i` (`Valid.sq_le`);
* a tighter bound for each state, `(x_k)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x₀)`
  (`Valid.sq_le_inv`). The checker computes `P⁻¹` itself and checks
  `P · P⁻¹ = 1` exactly, so the certificate needs no extra field. `(P⁻¹)ᵢᵢ`
  is never more than `1/ε`, and can be much less for the states that `P`
  weighs heavily. `englib-check` reports these numbers as
  `stateBoundFactors`;
* every component tends to `0` (`Valid.tendsto_zero`).

With a `disturbance`, for every trajectory of `x[k+1] = A x[k] + w[k]` with
`|w[k]ᵢ| ≤ δᵢ`, and with `ρ' = (1 + η) ρ` and `γ = Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`:

* `x[k]ᵢ² ≤ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ')) / ε`
  (`Cert.VerifiedLyapunov.disturbed_sq_le`): exponential decay towards the
  **ultimate bound** `(1 + 1/η) γ / ((1 − ρ') ε)`, which `englib-check`
  reports as `ultimateBound` (an exact rational);
* for each state, the tighter
  `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ'))`
  (`Cert.VerifiedLyapunov.disturbed_sq_le_inv`), with ultimate bounds
  `(P⁻¹)ᵢᵢ (1 + 1/η) γ / (1 − ρ')`, reported as `ultimateBounds` (one exact
  rational per state; Python: `ultimate_bounds`).

For one state, `(P⁻¹)ᵢᵢ V` is the best bound that the value of `V` alone
can give: it is reached on the edge of the ellipsoid `V(x) ≤ V`. Still, the
bound is sufficient, not tight: an ellipsoid argument is usually
conservative by one or two orders of magnitude
(`examples/python/digital_controller.py` compares it with a simulation).
A controller with a one-sample computation delay is certified by passing
the augmented matrix `[[A, B K], [I, 0]]` as `A`
(`Control.Delay`). A delay of `d` samples is certified by passing
`inputDelayLoop A B K d` (Python: `input_delay_loop`), whose state is the
plant state and the last `d` commands.

`examples/python/lyapunov.py` produces certificates: it solves
`AᵀPA − P = −I` exactly (so `P ≽ I`), and uses `ε = 1/2`,
`ρ = 1 − 1/(2·trace P)` and exact `LDLᵀ` factorisations. You may supply your
own `P` (for example from a floating-point LMI solver, rationalised): the
checker arbitrates.

**Limits.** Exact linear model only: sampling, saturation, model
uncertainty and nonlinear effects are not covered. Quantisation and
rounding are covered only through a `disturbance` whose bounds you must
justify, and a delay only through a fixed number of samples (one, or `d`),
which assumes the command always arrives exactly that late: jitter and
overruns are not covered. See [DISCLAIMER.md](../DISCLAIMER.md).

### Error messages

| Message | Cause |
|---|---|
| `A: expected n rows ...`, `D1: expected n entries ...` | shape (`n` is the number of rows of `A`) |
| `epsilon must be > 0` / `rho must satisfy 0 ≤ rho < 1` | scalars |
| `D1[i] is negative` | diagonal sign |
| `D2[i] is negative: rho·P - Aᵀ·P·A is not positive semidefinite, …` | `ρ` too small for this `P` (for instance the optimum of a floating-point LMI solver, claimed exactly) |
| `P - epsilon·I ≠ L1·diag(D1)·L1ᵀ` | first factorisation wrong |
| `rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ` | second factorisation wrong (e.g. certificate for another `A`) |
| `disturbance.bound[i] is negative`, `disturbance.eta must be > 0` | disturbance data |
| `disturbance: need (1 + eta)·rho < 1` | `η` too large for this `ρ` |

## Switched systems (`dlti-switched-lyapunov`)

A `dlti-switched-lyapunov` certificate claims that `x[k+1] = A_{s(k)} x[k]` is exponentially
stable for **every** switching sequence `s`: the matrix may change at every step among the
listed modes, and nobody controls which. Schema:
[`schemas/dlti-switched-lyapunov.schema.json`](../schemas/dlti-switched-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Switched.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`.

**Uncertain parameters.** The proof covers more than the listed modes: every matrix in their
convex hull, even one that changes at every step (`Cert.VerifiedSwitched.robust_sq_le_inv`;
for invariant ellipsoids `Cert.VerifiedSwitchedEllipsoid.robust_limit_le`). For a model affine
in parameters known within bounds, list the models at the corners of the box of parameters
(Python: `parameter_corners`, which checks that the model is affine).

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-switched-lyapunov"` | required |
| `P`, `epsilon`, `rho`, `L1`, `D1` | as for `dlti-lyapunov` | one `P` for every mode; `P − ε I = L1 · diag(D1) · L1ᵀ` |
| `modes` | list of `{ "A", "L2", "D2" }`, at least one | each mode's matrix and `ρ P − Aᵀ P A = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |

**What it proves.** For every switching sequence and every starting state:
`V(x[k]) ≤ ρᵏ V(x[0])`, `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])` (reported as `stateBoundFactors`), and
every state tends to `0` (`Cert.VerifiedSwitched.sq_le_inv`, `.tendsto_zero`). A delay that
changes at every step between `1` and `D` samples is certified by passing the `D` matrices of
`jitterLoop A B K D` (Python: `jitter_loop`) as the modes.

**Finding `P`.** `switched_lyapunov_certificate` tries the exact solution of
`Σ A_mᵀ P A_m − P = −I` and each mode's own Lyapunov equation. These often fail even when a
common `P` exists; it then searches for one (`common_lyapunov_search`, pure Python, no
dependency): the smallest `ρ`, by bisection, for which the ellipsoid method finds `P` with
`I ≼ P ≼ 1000 I` and `ρP − A_mᵀPA_m ≻ 0` in every mode. Each violated constraint gives a cut
through an eigenvector. The search is in floating point and untrusted: `P` is rounded to
fractions and the certificate is built and checked exactly. It takes seconds for a few states
and minutes beyond about eight (`examples/python/digital_controller.py`: 4 states, 2 modes,
about 7 s). A `P` from an LMI solver, rounded to fractions, can still be passed instead. The
same search is the last shape tried by `switched_invariant_ellipsoid_certificate`.

**Limits.** Each mode being stable on its own is not enough, and a common quadratic `V` is
sufficient, not necessary: a system stable under every switching may have no certificate of
this kind. Exact linear modes only; disturbances are not covered yet.

**Error messages** are those of `dlti-lyapunov`, plus `modes: at least one mode is needed`,
`modes[j].A: …` (shapes), `modes[j].D2[i] is negative: … (rho too small for this P)` and
`mode j: rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ (the factorisation does not fit this mode's A)`.

## Dwell time (`dlti-dwell-time`)

A `dlti-dwell-time` certificate claims that `x[k+1] = A_{s(k)} x[k]` decays whenever the modes
switch **slowly enough**: any two switches at least `τ` steps apart. Each mode can be stable
while switching at every step makes the state grow; then no `dlti-switched-lyapunov`
certificate exists, but a dwell time may. Schema:
[`schemas/dlti-dwell-time.schema.json`](../schemas/dlti-dwell-time.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/DwellTime.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov/DwellTime.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-dwell-time"` | required |
| `epsilon` | rational `> 0` | `V_m(x) ≥ ε ‖x‖²` for every mode |
| `lambda` | rational, `0 ≤ λ ≤ 1` | decay per step in every mode: `A_mᵀ P_m A_m ≼ λ P_m` |
| `jump` | rational `≥ 1` | cost of a switch: `P_b ≼ jump · P_a` |
| `dwell` | integer `≥ 1` | the dwell time `τ`, with `jump · λ^τ < 1` |
| `modes` | list of `{ "A", "P", "L1", "D1", "L2", "D2" }`, at least two | each mode's matrix and Lyapunov matrix, `P − ε I = L1 · diag(D1) · L1ᵀ`, `λ P − Aᵀ P A = L2 · diag(D2) · L2ᵀ` |
| `switches` | list of `{ "from", "to", "L", "D" }` | for every ordered pair of different modes, `jump · P_from − P_to = L · diag(D) · Lᵀ` |

**What it proves.** For every switching sequence whose switches are at least `τ` steps apart,
`V_{s(k)}(x[k]) ≤ jump · θ^{⌊k/τ⌋} V_{s(0)}(x[0])` with `θ = jump · λ^τ < 1`
(`Cert.VerifiedDwellTime.decay_of_dwell`), so every state decays
(`DwellTimeCert.Valid.sq_le_of_dwell`). The Lean library also proves the **average dwell
time** form: at most `N₀ + k/τ` switches before each step `k` give
`V ≤ jump^{N₀} θ^{⌊k/τ⌋} V(x[0])` (`DwellTimeCert.Valid.decay`).

**Producing one.** `dwell_time_certificate(As, dwell=None, Ps=None)` (Python, exact) takes as
shapes the Lyapunov solutions of `A_m / r` for a grid of scales `r` (a small `r` decays fast
but makes switches costly), finds `λ` and `jump` by exact bisection, and keeps the shortest
dwell time. A requested `dwell` that is too short is refused with the shortest one it can
certify.

**Limits.** Sufficient, not necessary: switching faster than `τ` may still be stable. Exact
linear modes, no disturbance. The bound is for the given modes; the switching itself (who
decides, and when) is not modelled.

**Error messages.**

| Message | Cause |
|---|---|
| `modes: a dwell time needs at least two modes` | one mode only |
| `switches: the switch from mode a to mode b is missing` | every ordered pair needs a factorisation |
| `jump·lambda^dwell = v ≥ 1: in τ steps a mode does not win back what a switch costs; … the shortest dwell time is t steps` | `dwell` too short for these `λ` and `jump` |
| `mode j: lambda·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ (mode j does not decay at lambda …)` | `λ` too small, or another `A` |
| `switch a → b: jump·P_a - P_b ≠ L·diag(D)·Lᵀ (… may cost more than jump …)` | `jump` too small |
| `mode j: P - epsilon·I ≠ L1·diag(D1)·L1ᵀ`, `… D[i] is negative` | positivity |

**With disturbances (`dlti-dwell-time-disturbance`).** With a disturbance at every step,
`x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]` and `|w[k]|² ≤ μ`, the state no longer decays to
zero, but a dwell time keeps it **bounded**. The certificate adds `kappa`, `mu`, `level`, and
per mode `B`, and replaces `L2`, `D2` by the invariance factorisation `LM`, `DM` of
`[[λP − AᵀPA, −AᵀPB], [−BᵀPA, κI − BᵀPB]]` (as for an
[invariant ellipsoid](#invariant-ellipsoids-dlti-invariant-ellipsoid-ctlti-invariant-ellipsoid)),
so that `V_m(A_m x + B_m w) ≤ λ V_m(x) + κ |w|²`. With `λ < 1`, `jump · λ^τ ≤ 1` and
`κ μ ≤ (1 − λ)(1 − jump · λ^τ) · level`, it proves: from `V(x[0]) ≤ level`, for every
switching sequence whose switches are at least `τ` steps apart and every such disturbance,
`V(x[k]) ≤ jump · level` at every step, so `x[k]ᵢ² ≤ (P_{s(k)}⁻¹)ᵢᵢ · jump · level`
(`Cert.VerifiedDisturbedDwell.sq_le`). Schema:
[`schemas/dlti-dwell-time-disturbance.schema.json`](../schemas/dlti-dwell-time-disturbance.schema.json);
definitions: `Englib/Control/InvariantEllipsoid/DwellTime.lean`. The proof follows the time
since the last switch: right after one, `V` may be `jump · level`; it shrinks at every step, and
after `τ` steps it is back below `level`, ready for the next switch.
`disturbed_dwell_certificate(modes, mu, dwell, Ps=None)` (Python, exact) takes `dwell` as the
machine's specification, the shapes of `dwell_time_certificate`, a few `λ` between the fastest
decay and 1, and keeps the smallest bound on a state. Such bounds are conservative: in the
example the bound is about 13 times the largest state seen in simulation, because one switch
may cost a factor `jump ≈ 33`. Besides the messages above, it refuses with
`kappa·mu = … > (1 − lambda)(1 − jump·lambda^dwell)·level …: between two switches the
disturbance may push V above level; the smallest level these allow is …` (the disturbance too
large, the level too small or the switching too fast), and with
`mode j: the invariance matrix of P, lambda and kappa ≠ LM·diag(DM)·LMᵀ` (another `A` or
`B`, or `κ` too small).

## Energy gain (`dlti-bounded-real`)

A `dlti-bounded-real` certificate claims that the system
`x[k+1] = A x[k] + B w[k]`, `z[k] = C x[k] + D w[k]` amplifies the energy of a disturbance `w`
by at most `γ²` in its output `z`: from rest, `Σ |z[k]|² ≤ γ² Σ |w[k]|²` for every disturbance
and every horizon. The smallest such `γ` is the `H∞` norm, the peak of the frequency response.
Schema: [`schemas/dlti-bounded-real.schema.json`](../schemas/dlti-bounded-real.schema.json);
authoritative definitions: `Englib/Control/HInfinity.lean`,
`Englib/Cert/Control/HInfinity.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-bounded-real"` | required |
| `A`, `B`, `C`, `D` | `n × n`, `n × m`, `p × n`, `p × m` rationals | the system, from disturbance `w` to output `z` |
| `P` | `n × n` rationals | storage matrix, `V(x) = xᵀ P x` |
| `gamma2` | rational | `γ²`, the square of the claimed gain (so that it stays rational) |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LM`, `DM` | `(n+m) × (n+m)`, `n+m` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0`, states first, then inputs |

where `M = [[P − AᵀPA − CᵀC, −(AᵀPB + CᵀD)], [−(BᵀPA + DᵀC), γ² I − BᵀPB − DᵀD]]`.

**What it proves.** The dissipation inequality `V(x[k+1]) + |z[k]|² ≤ V(x[k]) + γ² |w[k]|²`
(`BoundedRealCert.Valid.dissipation`), hence `Σ_{k<N} |z[k]|² ≤ V(x[0]) + γ² Σ_{k<N} |w[k]|²`
for every horizon (`Cert.VerifiedBoundedReal.energy_le`) and, from rest, the gain bound
(`Cert.VerifiedBoundedReal.gain_le`). `englib-check` reports `gamma2` exactly and
`gammaApprox` in floating point.

**Producing one.** `bounded_real_certificate(A, B, C, D)` (Python, standard library only)
finds `γ` by bisection with a floating-point Riccati solver (structure-preserving doubling),
adds a margin of 0.1 %, rounds `P` and `γ²` to fractions and factorises exactly;
`examples/python/hinf.py` compares the result with a frequency sweep.

**Limits.** An upper bound on the gain, not the exact `H∞` norm, and by itself not a proof of
stability (a part of the state that `z` does not see may grow; add a Lyapunov certificate).
An exact linear model only.

**Continuous time (`ctlti-bounded-real`).** The same fields for `ẋ = A x + B w`,
`z = C x + D w` (schema [`schemas/ctlti-bounded-real.schema.json`](../schemas/ctlti-bounded-real.schema.json),
`Englib/Control/HInfinity/Continuous.lean`), with the continuous bounded-real matrix
`M = [[−(AᵀP + PA) − CᵀC, −(PB + CᵀD)], [−(BᵀP + DᵀC), γ² I − DᵀD]]`. It proves
`V̇ + |z|² ≤ γ² |w|²` at every instant and, from rest, `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²` for every
continuous disturbance and every `T ≥ 0` (`Cert.VerifiedCTBoundedReal.gain_le`, over `ℝ`).
`ct_bounded_real_certificate(A, B, C, D)` maps the system to discrete time by the Cayley
transform (same `H∞` norm, same storage matrix), solves there and checks the continuous
matrix exactly. The rejection message reads `the continuous bounded-real matrix ...`.

**Error messages.**

| Message | Cause |
|---|---|
| `A: expected n rows ...` (and `B`, `C`, `D`, `P`, `L0`, `LM`, ...) | shapes |
| `gamma2 must be ≥ 0` | `γ²` negative |
| `D0[i] is negative` / `DM[i] is negative` | diagonal sign |
| `P ≠ L0·diag(D0)·L0ᵀ` | `P` not certified positive semidefinite |
| `the bounded-real matrix of P and gamma2 ≠ LM·diag(DM)·LMᵀ` | the gain is not proved for this system (too small `γ²`, another system, a wrong factorisation) |

## H2 norm (`dlti-h2`, `ctlti-h2`)

An `H₂` certificate claims that the squared `H₂` norm of a system is at most `ν`: kick the
system at rest with a unit impulse on each input in turn, and the output responses together
carry an energy of at most `ν`. For random disturbances (independent white noises of unit
intensity) it is the mean square output: the variance of a position under random shaking.
`H∞` bounds the worst disturbance, `H₂` the typical one. Schemas:
[`schemas/dlti-h2.schema.json`](../schemas/dlti-h2.schema.json),
[`schemas/ctlti-h2.schema.json`](../schemas/ctlti-h2.schema.json); authoritative
definitions: `Englib/Control/HTwo.lean`, `Englib/Control/HTwo/Continuous.lean`,
`Englib/Cert/Control/HTwo.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-h2"` or `"ctlti-h2"` | `x[k+1] = A x + B w` or `ẋ = A x + B w` |
| `A`, `B`, `C`, `D` | `n × n`, `n × m`, `p × n`, `p × m` rationals | the system, `z = C x + D w`; `D = 0` in continuous time |
| `P` | `n × n` rationals | output-energy matrix, `V(x) = xᵀ P x` |
| `nu` | rational | the claimed bound `ν` on the squared norm |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LM`, `DM` | `n × n`, `n` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0` |

where `M = P − AᵀPA − CᵀC` (discrete) or `M = −(AᵀP + PA) − CᵀC` (continuous), and the
checker also requires `trace(BᵀPB + DᵀD) ≤ ν`.

**What it proves.** Without input, the output energy of every motion is at most `V(x₀)`
(`H2Cert.Valid.free_energy_le`, `CTH2Cert.Valid.free_energy_le`); the impulse responses
`z_j` from rest satisfy `Σ_j Σ_{k<N} |z_j[k]|² ≤ ν` for every horizon
(`Cert.VerifiedH2.impulse_energy_le`) or, over `ℝ`, `Σ_j ∫₀ᵀ |z_j|² ≤ ν` for every `T ≥ 0`
(`Cert.VerifiedCTH2.impulse_energy_le`). `englib-check` reports `nu` and `h2NormApprox`
(`√ν`).

**Producing one.** `h2_certificate(A, B, C, D)` and `ct_h2_certificate(A, B, C)` (Python,
standard library only) solve the Lyapunov equation exactly with `CᵀC + εI`
(`H2_EPSILON = 10⁻⁶`), so `ν` exceeds the exact value by about `ε`.

**Limits.** The deterministic definition (impulse responses) is proved, not the statement
about white noise, which needs probability theory. An upper bound, not the exact norm, and by
itself not a proof of stability. In sampled time, unit noise per step carries `h` times the
energy of continuous unit-intensity noise held for `h` seconds: compare `ν/h` with the
continuous value.

**Error messages.**

| Message | Cause |
|---|---|
| `A: expected n rows ...` (and `B`, `C`, `D`, `P`, `L0`, `LM`, ...) | shapes |
| `D0[i] is negative` / `DM[i] is negative` | diagonal sign |
| `P ≠ L0·diag(D0)·L0ᵀ` | `P` not certified positive semidefinite |
| `P − AᵀPA − CᵀC ≠ LM·diag(DM)·LMᵀ` (or `−(AᵀP + PA) − CᵀC ...`) | `P` does not bound the output energy of this system |
| `trace(BᵀPB + DᵀD) = t > nu = ν: the claimed bound is too small` | `ν` below what `P` proves |
| `D must be 0 in continuous time` | a direct feedthrough makes the continuous `H₂` norm infinite |

## Optimal control (`dlti-lqr`)

A `dlti-lqr` certificate is about a state feedback `u = F x` on `x[k+1] = A x + B u`, judged by
the cost `J = Σ_k (x[k]ᵀ Q x[k] + u[k]ᵀ R u[k])`. It proves three things: the gain costs at
most `x₀ᵀ P x₀` from every starting state; **no input sequence** (whatever controller made it)
costs less than `x₀ᵀ Pl x₀`, counting its end state; and so the gain is within the factor
`1 + gap` of the best. The best gain (the linear-quadratic regulator) comes from a Riccati
equation whose solution is seldom rational: the certificate brackets it instead of trusting
it. Schema: [`schemas/dlti-lqr.schema.json`](../schemas/dlti-lqr.schema.json); authoritative
definitions: `Englib/Control/LQR.lean`, `Englib/Cert/Control/LQR.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-lqr"` | |
| `A`, `B` | `n × n`, `n × m` rationals | the model |
| `Q`, `R` | `n × n`, `m × m` rationals | weights of the states and of the commands |
| `F` | `m × n` rationals | the gain: `u = F x` |
| `P` | `n × n` rationals | upper bound: the cost of `F` from `x₀` is at most `x₀ᵀ P x₀` |
| `Pl` | `n × n` rationals | lower bound: no input sequence costs less than `x₀ᵀ Pl x₀` |
| `gap` | rational `≥ 0` | `F` costs at most `1 + gap` times the best |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LU`, `DU` | `n × n`, `n` | `P − (A+BF)ᵀP(A+BF) − Q − FᵀRF = LU · diag(DU) · LUᵀ`, `DU ≥ 0` |
| `LL`, `DL` | `(n+m) × (n+m)`, `n+m` | `[[Q + AᵀPlA − Pl, AᵀPlB], [BᵀPlA, R + BᵀPlB]] = LL · diag(DL) · LLᵀ` (states first, then inputs), `DL ≥ 0` |
| `LG`, `DG` | `n × n`, `n` | `(1 + gap) Pl − P = LG · diag(DG) · LGᵀ`, `DG ≥ 0` |

**What it proves.** The cost of `F` over any horizon is at most `x₀ᵀ P x₀`
(`Cert.VerifiedLQR.cost_le`); for every input sequence `u` and horizon `N`,
`x₀ᵀ Pl x₀ ≤ J_N(u) + x[N]ᵀ Pl x[N]` (`LQRCert.Valid.le_cost`); so the cost of `F` is at most
`(1 + gap)(J_N(u) + x[N]ᵀ Pl x[N])` (`LQRCert.Valid.cost_le_gap`), and at most
`(1 + gap) J_N(u)` for every `u` that brings the state to rest at step `N`
(`Cert.VerifiedLQR.cost_le_gap_of_rest`). `englib-check` reports `gap`.

**Producing one.** `lqr_certificate(A, B, Q, R, F=None)` (Python, standard library only)
solves the Riccati equation in floating point (`dare`, `lqr_gain`), rounds the gain to 9
significant digits (or takes the given `F`), solves the closed-loop equation exactly with
`Q + FᵀRF + εI` for `P`, shrinks the Riccati solution a little for `Pl` until its matrix
inequality holds exactly, and finds the gap. `lqr_cost_bounds(cert, x0)` gives
`(x₀ᵀ Pl x₀, x₀ᵀ P x₀)`. Example: [`lqr_servo.py`](../examples/python/lqr_servo.py).

**Limits.** About the model `A`, `B` only: an uncertain plant needs a robust certificate. The
cost is deterministic (no noise). `Q` and `R` need not be positive semidefinite for the
theorems, but the producer needs `R + BᵀPB` positive definite and usually `Q` too.

**Error messages.**

| Message | Cause |
|---|---|
| `A: expected n rows ...` (and every matrix) | shapes |
| `the gap g is negative` | `gap < 0` |
| `P ≽ 0 is not proved: ...` | `D0` negative, or `P ≠ L0·diag(D0)·L0ᵀ` |
| `the cost of the gain F is not proved to be at most xᵀPx: ...` | `DU` negative, or the upper matrix differs from its factorisation (wrong `P`, or `F` changed) |
| `the lower bound Pl on every controller's cost is not proved: ...` | `DL` negative, or the lower matrix differs from its factorisation (`Pl` too large) |
| `the gap g is not proved: the cost of F may be more than 1 + gap times the best ...` | `(1 + gap) Pl − P` not certified: the claimed gap is too small |

## Position control (`servo-tracking`)

A `servo-tracking` certificate bounds how far a servo lags its planned motion. The axis is
`x[k+1] = A x + B u + E d` (`d`: a load); the planned motion `r` is a motion of the model with
the command that produces it, `r[k+1] = A r + B u_ff`; the controller sends
`u = u_ff + δ + F (x − r)`, where `δ` is the error of the feedforward. Whatever the planned
motion, the error `e = x − r` follows `e[k+1] = (A + BF) e + [B E] (δ, d)`, so the certificate
is an invariant ellipsoid of this error system (the fields of `dlti-invariant-ellipsoid`): every
limit on the error (the following error of a coordinate, the correction `F e` of a command)
holds at every step **for every planned motion of the model**, every feedforward error and load
with `|δ|² + |d|² ≤ μ` at each step, and an error that starts in the ellipsoid (for example at
zero). Schema: [`schemas/servo-tracking.schema.json`](../schemas/servo-tracking.schema.json);
authoritative definitions: `Englib/Control/Servo.lean`, `Englib/Cert/Control/Servo.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"servo-tracking"` | |
| `A`, `B`, `E` | `n × n`, `n × m`, `n × q` rationals | the axis, its commands and its loads |
| `F` | `m × n` rationals | the gain on the error |
| `P`, `lambda`, `kappa`, `mu`, `limits` | as `dlti-invariant-ellipsoid` | for the error system |
| `LM`, `DM` | `(n+m+q) × (n+m+q)`, `n+m+q` | the invariance matrix factorised: states, then commands, then loads |

**What it proves.** `servo_error_eq`: the error is the trajectory of the error system;
`Cert.VerifiedServo.limit_le`: `(h_j · (x[k] − r[k]))² ≤ b_j²` for every limit `j` and step `k`.

**Producing one.** `servo_certificate(A, B, E, F, mu, limits)` (Python, standard library only)
builds the error system and its invariant ellipsoid; `following_bound(A, B, E, F, mu, state)`
finds by bisection the smallest following error this construction proves. Example:
[`servo_tracking.py`](../examples/python/servo_tracking.py).

**Limits.** A linear model of the axis; no saturation of the motor (put a limit on the
correction and keep the feedforward below the motor's limit minus it). A planned motion that
the model cannot follow exactly adds its mismatch to `δ`. The bound covers the worst sequence
of loads, so typical errors are much smaller.

**Error messages.** Those of `dlti-invariant-ellipsoid`, after `the error system
e⁺ = (A + BF) e + [B E] (δ, d) is not proved to stay in the ellipsoid:`; and the shapes of `A`,
`B`, `E`, `F`.

## Small-gain theorem (`dlti-small-gain`)

Two systems in a loop, each reading the other's outputs: a plant and its controller, or a
closed loop and the error its model leaves out (unmodelled dynamics, known only by a bound on
its gain). A `dlti-small-gain` certificate holds two `dlti-bounded-real` certificates, with
energy gains `γ₁`, `γ₂`; the checker checks both and that `γ₁²γ₂² < 1`. Then a signal that goes
round the loop comes back smaller, and the loop cannot build up energy. Schema:
[`schemas/dlti-small-gain.schema.json`](../schemas/dlti-small-gain.schema.json); authoritative
definitions: `Englib/Control/SmallGain.lean`, `Englib/Cert/Control/SmallGain.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-small-gain"` | |
| `first` | `dlti-bounded-real` certificate | `m` inputs, `p` outputs |
| `second` | `dlti-bounded-real` certificate | `p` inputs, `m` outputs |

**What it proves.** For every pair of trajectories with `w₁ = z₂ + r₁`, `w₂ = z₁ + r₂`: without
outside inputs, `(1 − γ₁²γ₂²) Σ_{k<N} |z₁|² ≤ V₁(x₁₀) + γ₁² V₂(x₂₀)` over every horizon (from
rest, the outputs stay zero; `Cert.VerifiedSmallGain.free`); with outside inputs, for every
`ε > 0`, `(1 − q) Σ |z₁|² ≤ V₁ + γ₁²(1+ε) V₂ + γ₁²(1+1/ε) Σ |r₁|² + γ₁²γ₂²(1+ε)(1+1/ε) Σ |r₂|²`
with `q = γ₁²γ₂²(1+ε)²` (`Cert.VerifiedSmallGain.energy_le`): a finite energy gain when
`q < 1`.

**Producing one.** `small_gain_certificate(first, second)` (Python, standard library only),
with `(A, B, C, D)` of each system; each gain is proved by `bounded_real_certificate`. Example:
[`small_gain.py`](../examples/python/small_gain.py).

**Limits.** Bounds on the outputs, not on states that no output sees. The theorems assume
trajectories that satisfy the loop; whether the loop has a solution when both systems have
direct feedthroughs is not checked. The bound on the neglected dynamics is an input.

**Error messages.** Those of `dlti-bounded-real`, after `first system:` or `second system:`;
`the systems do not close a loop: ...` (shapes); `the loop gain is not below one: γ₁²γ₂² = q
...`.

## Feedback linearization (`feedback-linearization`)

For a polynomial system `ẋ = f(x) + g(x) u`, a feedback `u = α(x) + β(x) v` can cancel the
nonlinearity: in new coordinates `z = T(x)` the system becomes exactly linear,
`ż = A z + B v` (Slotine and Li, chapter 6). The checker proves the identity
`∇T_l(x) · (f(x) + g(x)(α(x) + β(x) v)) = (A T(x) + B v)_l` as polynomials in `x` and `v`.
With an optional gain `v = K z` and a Lyapunov certificate of `A + B K`, it also proves
that `z(t) = T(x(t))` decays exponentially along every motion of the nonlinear system. Schema:
[`schemas/feedback-linearization.schema.json`](../schemas/feedback-linearization.schema.json);
authoritative definitions: `Englib/Control/FeedbackLinearization.lean`,
`Englib/Cert/Control/FeedbackLinearization.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"feedback-linearization"` | |
| `f` | `n` polynomials | the drift |
| `g` | `n × m` polynomials | the input fields |
| `alpha`, `beta` | `m`, `m × m` polynomials | the feedback `u = α(x) + β(x) v` |
| `T` | `r` polynomials | the new coordinates |
| `A`, `B` | `r × r`, `r × m` rationals | the claimed linear dynamics of `z` |
| `K` | `m × r` rationals, optional | the gain `v = K z` |
| `closedLoop` | object, optional | a Lyapunov certificate of `A + B K` (with `K`): the fields of `ctlti-lyapunov` (`P`, `epsilon`, `alpha`, `L1`, `D1`, `L2`, `D2`) without `kind` and `A`, which the checker computes |

Polynomials are lists of terms `{"c": rational, "e": [exponents]}` as in `sos-lyapunov`; only the
`n` state variables may appear in `f`, `g`, `alpha`, `beta` and `T` (in the identity, the
variables `x_n, …, x_{n+m−1}` stand for the new inputs).

**What it proves.** `Cert.VerifiedFeedbackLin.hasDerivAt`: along every motion under
`u = α(x) + β(x) v(t)`, `d/dt T(x(t)) = A T(x(t)) + B v(t)`; `Cert.VerifiedFeedbackLin.decay`:
with `v = K T(x)`, `V(z(t)) ≤ e^{−2α(t−s)} V(z(s))` for the Lyapunov function `V` of the closed
loop.

**Producing one.** `feedback_linearization_certificate(f, g, alpha, beta, T, A, B, K=None)`
(Python, standard library only; polynomials as dicts `{exponents: coefficient}`); with `K`, the
Lyapunov certificate of `A + B K` comes from `ct_lyapunov_certificate`. Example:
[`feedback_linearization.py`](../examples/python/feedback_linearization.py).

**Limits.** Polynomial models only. The identity holds for all `x`, but the commands it asks for
may exceed the actuator's limits far from the origin; the theorems are about `z = T(x)`, and that
`T` determines `x` is a separate claim.

**Error messages.**

| Message | Cause |
|---|---|
| `f: expected n polynomials ...` (and `g`, `alpha`, `beta`, `T`) | shapes |
| `T[l] uses x_k, but only the n state variables ... may appear in it` | a polynomial uses the new inputs or a missing state |
| `coordinate z_l = T_l(x) does not move linearly: ... the coefficient of x0^2·x1 is a in ∇T_l·(f + g u) but b in (A z + B v)_l` | the identity fails; the first differing monomial |
| `K is given without closedLoop` / `closedLoop is given without the gain K` | both or neither |
| `closedLoop: with this gain K, ... the Lyapunov certificate is not one of the loop A + B K` | the gain was changed, or the certificate is of another loop |
| `closedLoop: P - epsilon·I ≠ ...`, `closedLoop.D1[i] is negative`, ... | the Lyapunov witness is wrong |

## Sliding-mode control (`sliding-mode`)

Sliding-mode control (Slotine and Li, chapter 7) tracks a reference with a model known only up
to a bound. For a second-order plant tracked with the error `e`, the sliding variable is
`s = ė + λ e`; the command cancels the model's estimate and adds a switching term `c` with
`s c ≥ k |s|` outside a boundary layer `|s| ≤ φ` (a saturation `k sat(s/φ)`, against
chattering), so that `ṡ = d − c` with the model error `|d| ≤ F`. The checker checks the design
numbers; the theorems hold for **every** model error within the bound. Schema:
[`schemas/sliding-mode.schema.json`](../schemas/sliding-mode.schema.json); authoritative
definitions: `Englib/Control/SlidingMode.lean`, `Englib/Cert/Control/SlidingMode.lean`.

| Field | Meaning | Condition |
|---|---|---|
| `F` | bound on the model error `|d|` | `≥ 0` |
| `eta` | reaching margin `η` | `> 0` |
| `k` | switching gain | `≥ F + η` |
| `phi` | boundary layer `φ` | `≥ 0` |
| `lambda` | surface slope `λ` | `> 0` |
| `s0`, `e0` | bounds on the initial `|s|` and `|e|` | `≥ 0` |
| `reach` | claimed time by which `|s| ≤ φ` | `≥ max(0, (s0 − φ)/η)` |
| `peak` | claimed bound on `|e(t)|`, `t ≥ 0` | `≥ max(e0, max(s0, φ)/λ)` |

All values are exact rationals.

**What it proves.** `Cert.VerifiedSlidingMode.reach_le`: `|s(t)| ≤ φ` for `t ≥ reach`;
`Cert.VerifiedSlidingMode.error_le`: `|e(t)| ≤ peak` for `t ≥ 0`. Underneath:
`|s(t)| ≤ max(|s(a)| − η (t − a), φ)` (`SlidingMode.abs_le_max`) and
`|e(t)| ≤ |e(a)| e^{−λ(t−a)} + (S/λ)(1 − e^{−λ(t−a)})` while `|s| ≤ S`
(`SlidingMode.abs_error_le`): after reaching, the error tends to within `φ/λ`.

**Producing one.** `sliding_mode_certificate(F, eta, phi, lam, s0, e0, k=None)` (Python,
standard library only) gives the tightest `reach` and `peak`. Example:
[`sliding_mode.py`](../examples/python/sliding_mode.py).

**Limits.** `s` is assumed differentiable, which covers a continuous saturation (`φ > 0`); an
ideal switch (`φ = 0`) has solutions only in Filippov's sense, which the theorems do not model.
Continuous time: the sampling of a digital controller, measurement noise and the actuator's
limits are not modelled.

**Error messages.**

| Message | Cause |
|---|---|
| `the switching gain is too small to dominate the model error: k = ... but F + eta = ... is needed` | `k < F + η` |
| `the claimed reaching time is too short: ... guaranteed only after ..., not ...` | `reach` below `(s0 − φ)/η` |
| `the claimed peak error ... is too small: the guaranteed bound is ...` | `peak` below `max(e0, max(s0, φ)/λ)` |
| `eta (the reaching margin) must be > 0`, ... | a sign condition |

## Passivity (`dlti-passivity`, `ctlti-passivity`)

A passivity certificate claims that a system cannot create energy. Push on it with `w` (a
force, a current) and measure the matching `z` (the velocity at the same point, the voltage):
`w · z` is the power put in, and from rest the energy put in is never negative. Two passive
systems connected together stay passive, so a robot touching an unknown passive environment,
or two parts of a grid or a structure, can be proved stable part by part. The input excess
`ν` and the output excess `ρ` are margins of dissipation. Schemas:
[`schemas/dlti-passivity.schema.json`](../schemas/dlti-passivity.schema.json),
[`schemas/ctlti-passivity.schema.json`](../schemas/ctlti-passivity.schema.json);
authoritative definitions: `Englib/Control/Passivity.lean`,
`Englib/Control/Passivity/Continuous.lean`, `Englib/Cert/Control/Passivity.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-passivity"` or `"ctlti-passivity"` | `x[k+1] = A x + B w` or `ẋ = A x + B w` |
| `A`, `B`, `C`, `D` | `n × n`, `n × m`, `m × n`, `m × m` rationals | the system, `z = C x + D w`, with as many outputs as inputs |
| `P` | `n × n` rationals | storage matrix, `V(x) = xᵀ P x` (the stored energy) |
| `nu`, `rho` | rationals | the input and output excesses (`0` for plain passivity; negative values bound a shortage) |
| `L0`, `D0` | `n × n`, `n` | `P = L0 · diag(D0) · L0ᵀ`, `D0 ≥ 0` |
| `LM`, `DM` | `(n + m) × (n + m)`, `n + m` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0` (states first, then inputs) |

where, with the supply rate `s(w, z) = 2 w · z − ν |w|² − ρ |z|²`,

- discrete: `M = [[P − AᵀPA − ρCᵀC, Cᵀ − AᵀPB − ρCᵀD], [·, D + Dᵀ − BᵀPB − νI − ρDᵀD]]`,
  so that `V(x[k+1]) ≤ V(x[k]) + s(w[k], z[k])`;
- continuous: `M = [[−(AᵀP + PA) − ρCᵀC, Cᵀ − PB − ρCᵀD], [·, D + Dᵀ − νI − ρDᵀD]]`, so
  that `V̇ ≤ s(w, z)`.

**What it proves.** From rest, `ν Σ |w[k]|² + ρ Σ |z[k]|² ≤ 2 Σ w[k] · z[k]` for every input
and horizon (`Cert.VerifiedPassivity.passive`) or, over `ℝ` and for every continuous input,
`ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z` (`Cert.VerifiedCTPassivity.passive`); with
`ν, ρ ≥ 0` the energy put in is never negative (`PassivityCert.Valid.energy_nonneg`,
`CTPassivityCert.Valid.energy_nonneg`). `englib-check` reports the verdict (`passive`,
`strictly-passive` or `passive-with-shortage`), `nu` and `rho`.

**Producing one.** `passivity_certificate(A, B, C, D, nu, rho)` and
`ct_passivity_certificate(A, B, C, D, nu, rho)` (Python, standard library only) solve a
Riccati equation for the passivity supply in floating point (through the Cayley transform in
continuous time), round `P` to fractions and factorise exactly. With `D = 0` in continuous
time `P B = Cᵀ` must hold exactly, and the rounded `P` is projected onto it. When the system
has no margin to spare (damping on a few states of a structure with several modes) the
floating-point search may not settle: pass `P=` yourself, for example the physical energy
(`diag(k, m)` for a spring `k` and a mass `m`).

**Limits.** Passivity for the stated linear model and storage `V`; it is not a proof of
stability by itself (a part of the state that `z` does not see may grow). A discrete-time
system needs a direct term: with `D = 0` only `ν ≤ 0` is possible. Passivity depends on
pairing each input with its own output: a sensor away from the actuator (non-collocated) is
usually not passive.

**Error messages.**

| Message | Cause |
|---|---|
| `C has r rows but B has m columns: ... as many outputs as inputs` | passivity pairs each input with one output |
| `A: expected n rows ...` (and `B`, `C`, `D`, `P`, `L0`, `LM`, ...) | shapes |
| `D0[i] is negative` / `DM[i] is negative` | diagonal sign |
| `P ≠ L0·diag(D0)·L0ᵀ` | `P` not certified positive semidefinite |
| `the passivity matrix has M[input j, input j] = v < 0: ... a pulse on input j takes out more energy than it puts in` | `ν` or `ρ` too large, or the system is not passive |
| `the passivity matrix has M[state i, state i] = v < 0: ... does not dissipate enough` | `P` is not a storage function with these excesses (`ρ` too large, another system) |
| `the passivity matrix of P, nu and rho ≠ LM·diag(DM)·LMᵀ` | passivity not proved for this system (wrong `P` or factorisation, a non-collocated output) |

## Invariant ellipsoids (`dlti-invariant-ellipsoid`, `ctlti-invariant-ellipsoid`)

An invariant-ellipsoid certificate claims a **safe operating region** for a closed loop. A
controller `u = K x` is designed for a linear model, but a real motor gives at most its rated
force and a real valve opens at most fully. The certificate gives an ellipsoid of starting
states `xᵀ P x ≤ 1` that the motion never leaves, even when a disturbance `w` with `|w|² ≤ μ`
acts at every step (or every instant), and in which every named limit `|h · x| ≤ b` holds: with
the rows of `K`, the commands never exceed the actuator limits, so the linear model stays
valid. Schemas:
[`schemas/dlti-invariant-ellipsoid.schema.json`](../schemas/dlti-invariant-ellipsoid.schema.json),
[`schemas/ctlti-invariant-ellipsoid.schema.json`](../schemas/ctlti-invariant-ellipsoid.schema.json);
authoritative definitions: `Englib/Control/InvariantEllipsoid.lean`,
`Englib/Control/InvariantEllipsoid/Continuous.lean`,
`Englib/Cert/Control/InvariantEllipsoid.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dlti-invariant-ellipsoid"` or `"ctlti-invariant-ellipsoid"` | `x[k+1] = A x + B w` or `ẋ = A x + B w` |
| `A`, `B` | `n × n`, `n × m` rationals | the closed loop (`A = A_plant + B_u K`) and the disturbance input (rows of length 0: none) |
| `P` | `n × n` rationals | the ellipsoid `xᵀ P x ≤ 1` |
| `lambda` (discrete) or `alpha` (continuous) | rational | decay factor per step, or decay rate |
| `kappa`, `mu` | rationals | weight of the disturbance, and the bound on `|w|²` |
| `LM`, `DM` | `(n + m) × (n + m)`, `n + m` | `M = LM · diag(DM) · LMᵀ`, `DM ≥ 0` (states first, then disturbances) |
| `limits` | list of `{name, h, b2, L, D}` | `(h · x)² ≤ b2` in the ellipsoid; `[[b2, hᵀ], [h, P]] = L · diag(D) · Lᵀ`, `D ≥ 0` (the bound first) |

where

- discrete: `M = [[λP − AᵀPA, −AᵀPB], [·, κI − BᵀPB]]`, with `λ, κ ≥ 0` and `λ + κμ ≤ 1`,
  so that `V(x[k+1]) ≤ λ V(x[k]) + κ |w[k]|²` keeps `V ≤ 1`;
- continuous: `M = [[−(AᵀP + PA) − αP, −PB], [·, κI]]`, with `κ ≥ 0` and `κμ ≤ α`, so that
  `V̇ ≤ −αV + κ|w|² ≤ 0` on the boundary `V = 1`;
- each limit: `b2 > 0` and `[[b2, hᵀ], [h, P]] ≽ 0`, which gives `(h · x)² ≤ b2 · xᵀPx`.

**What it proves.** From any `x₀` with `x₀ᵀ P x₀ ≤ 1`, under every disturbance with
`|w|² ≤ μ` at every step (every instant), the state stays in the ellipsoid and
`(h_j · x)² ≤ b_j²` for every limit `j`, at every step `k`
(`Cert.VerifiedInvariantEllipsoid.limit_le`) or, over `ℝ`, every time `t ≥ 0`
(`Cert.VerifiedCTInvariantEllipsoid.limit_le`). Without disturbance, `V` decays like `λᵏ` or
`e^{−αt}` (`InvariantEllipsoidCert.Valid.decay`, `CTInvariantEllipsoidCert.Valid.decay`).
`englib-check` reports the verdict `invariant`, the rate, `mu` and each limit with `b`.

**Operating boxes (`starts`).** An optional `"starts": [[...], ...]` lists
states that must lie in the ellipsoid, for instance the corners of a box of operating states;
each is checked exactly (`sᵀPs ≤ 1`). Since any limit makes `P` positive semidefinite, the
ellipsoid is convex (`Core.QuadForm.Convex`), so the limits hold from **every state in the
convex hull of the starts** (`Cert.VerifiedInvariantEllipsoid.hull_limit_le`,
`Cert.VerifiedSwitchedEllipsoid.hull_limit_le`, and over `ℝ`
`Cert.VerifiedCTInvariantEllipsoid.hull_limit_le`): four corners cover a whole box of positions
and speeds. Several certificates with the same `starts`, each with some of the limits, prove
all their limits together from the hull (each claim holds on its own); this helps when
different limits bind in different directions. A start outside is refused with
`starts[j] = (…) is outside the ellipsoid: xᵀPx = v > 1, so nothing is proved from it`.

**Producing one.** `invariant_ellipsoid_certificate(A, B, limits, mu, P=None, continuous=False)`
(Python, standard library only, exact) takes the closed loop, the disturbance input and a list
of `(name, h, b)`. The shape `P₀` solves the exact Lyapunov equation (or is given); the largest
decay rate of that shape is found by bisection with exact `LDLᵀ`; the disturbance weight is
the trace of a Schur complement, rounded up; and `P₀` is scaled so that the ellipsoid touches
the tightest limit (the largest ellipsoid of this shape). When `μ` is too large for the limits,
it says so and gives the largest `μ` this shape can certify. `ellipsoid_contains(cert, x)` tells
whether a starting state is covered. With `starts=[…]`, when the ellipsoid of the shape `P₀`
misses a start, an LMI search in pure Python looks for another shape: for each rate of a grid
(`λ = 1 − 1/k` in discrete time; multiples of the decay rate of `P₀` for `α`), the ellipsoid
method maximises a common margin of every invariance matrix, every limit matrix and every
`1 − sᵀPs`; the best `P` is rounded to fractions and the certificate built exactly.
`switched_invariant_ellipsoid_certificate` takes `starts` too.
`largest_operating_box(A, B, limits, mu, corners, continuous=False)` scales a box (its
corners) up or down by bisection to the largest the search certifies, and returns the factor
and the certificate; it is the largest found, not a proof that no larger box exists.

**Limits.** The claims hold for the linear closed loop inside the ellipsoid: they show that
the commands never reach saturation from there, not how a saturated system behaves. Nothing is
claimed for a start outside the ellipsoid. Without `starts`, the ellipsoid has the shape of
`P₀`; another shape may cover more starting states. With `starts`, the search finds one
ellipsoid that contains them, not the largest one. The disturbance bound is on `|w|²` at every moment, not on its
energy.

**Error messages.**

| Message | Cause |
|---|---|
| `lambda + kappa·mu = v > 1: a disturbance of size mu could push the state out` | `μ` too large for this `P` (discrete) |
| `kappa·mu = v > alpha: ... could push the state out` | the same in continuous time |
| `the invariance matrix has M[disturbance j, disturbance j] = v < 0: kappa is too small` | `κ` too small |
| `the invariance matrix has M[state i, state i] = v < 0: ... does not decay at lambda` | `λ` too small or `α` too large for this `P` |
| `the invariance matrix of P, ... ≠ LM·diag(DM)·LMᵀ (P is not shown invariant for this closed loop ...)` | invariance not proved (another `A` or `B`, a wrong `P` or factorisation) |
| `limit "name": b2 = v must be positive` | a limit with a zero or negative bound |
| `limit "name": [[b2, hᵀ], [h, P]] ≠ L·diag(D)·Lᵀ: the ellipsoid reaches (h · x)² = r along it, beyond b2` | the ellipsoid crosses this limit (shrink it by scaling `P` up) |
| `limit "name": D[i] is negative` / `DM[i] is negative` | diagonal sign |

**Switched closed loops (`dlti-switched-invariant-ellipsoid`).** When the closed loop changes
at every step among several modes, `x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]` (a payload
picked up and dropped, a command that arrives one or two samples late), one ellipsoid can be
certified for **every** switching sequence. The certificate has a common `P`, `lambda`,
`kappa`, `mu` and `limits`, and `modes`, a list of `{ "A", "B", "LM", "DM" }` with one
invariance factorisation per mode (the same number of disturbance inputs in each). Schema:
[`schemas/dlti-switched-invariant-ellipsoid.schema.json`](../schemas/dlti-switched-invariant-ellipsoid.schema.json);
definitions: `Englib/Control/InvariantEllipsoid/Switched.lean`. It proves that a state that
starts in the ellipsoid stays in it and every limit holds, at every step, whatever the mode
(`Cert.VerifiedSwitchedEllipsoid.limit_le`). Each mode is checked as a one-mode certificate
first, so a refusal starts with `mode j:` and then the message of the table above.
`switched_invariant_ellipsoid_certificate(modes, limits, mu, P=None)` (Python, exact) tries
as common shape the exact solution of `Σ A_mᵀ P A_m − P = −I`, then each mode's own Lyapunov
matrix, then the result of `common_lyapunov_search`; pass `P` (for instance from an LMI
solver, rounded) when none works. When no common
`P` exists at all, slow switching may still be stable: see
[Dwell time](#dwell-time-dlti-dwell-time).

## Sector nonlinearities (`dlti-sector`)

A `dlti-sector` certificate claims that the Lur'e system `x[k+1] = A x[k] + B φ[k]`,
`y = C x`, is exponentially stable **for every nonlinearity** whose channels stay in their
sectors: `(φᵢ − aᵢ yᵢ)(φᵢ − bᵢ yᵢ) ≤ 0`, so `φᵢ` lies between `aᵢ yᵢ` and `bᵢ yᵢ`. A
saturation or a dead zone is in `[0, 1]`; an actuator that gives between 50 % and 100 % of the
command is in `[1/2, 1]`. The nonlinearity may change with time. Schema:
[`schemas/dlti-sector.schema.json`](../schemas/dlti-sector.schema.json); definitions:
`Englib/Control/Sector.lean`, `Englib/Cert/Control/Sector.lean`.

| Field | Type | Meaning |
|---|---|---|
| `A`, `B`, `C` | matrices | `n × n`, `n × m`, `m × n`: the linear part, `m` nonlinear channels |
| `a`, `b` | `m` rationals | lower and upper slopes of the sectors |
| `P` | `n × n` | the Lyapunov matrix, `V(x) = xᵀPx` |
| `epsilon`, `L1`, `D1` | | `P − εI = L1·diag(D1)·L1ᵀ`, `ε > 0`, `D1 ≥ 0` |
| `rho` | rational | `0 ≤ ρ < 1`: `V` shrinks by `ρ` per step |
| `tau` | `m` rationals | multipliers `τᵢ ≥ 0` (S-procedure) |
| `L2`, `D2` | `(n+m) × (n+m)`, `n+m` | the sector matrix `[[ρP − AᵀPA + Cᵀ diag(τab) C, −AᵀPB − Cᵀ diag(τ(a+b))/2], [·, diag(τ) − BᵀPB]] = L2·diag(D2)·L2ᵀ`, `D2 ≥ 0` (states first) |

The checker proves `V(x[k]) ≤ ρᵏ V(x[0])`, `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])` and convergence to
`0` for every motion whose nonlinearities stay in their sectors
(`Cert.VerifiedSector.sq_le_inv`, `Cert.VerifiedSector.tendsto_zero`). This is the
discrete-time circle criterion: it is sufficient, not necessary, so a missing certificate does
not prove instability. A sector that holds only for small `y` (for example around an
operating point) gives nothing here. For a loop `u = −sat(K x)` on `x[k+1] = A x + B_u u`,
take `B = −B_u` and `C = K`.

Python: `sector_certificate(A, B, C, sectors, P=None, tau=None)` searches `P` and `τ` by an
LMI in pure Python (the ellipsoid method with a bisection on `ρ`), rounds them to fractions
and chooses the smallest exact `ρ` that works for them. Refusals name the condition:
`tau[i]` negative, a negative `D2` (the sector matrix is not positive semidefinite: `ρ` too
small, a sector too wide, or another `P` or `τ`), a negative diagonal entry of the sector
matrix (named by state or channel: then no factorisation can exist), or a factorisation that
does not fit the system, the sectors or `P`.

**Continuous time (`ctlti-sector`).** The same claim for `ẋ = A x + B φ(t)`, `y = C x`:
the fields are those of `dlti-sector` with `alpha` (`α > 0`) instead of `rho`, and the sector
matrix `[[−(AᵀP + PA) − 2αP + Cᵀ diag(τab) C, −PB − Cᵀ diag(τ(a+b))/2], [·, diag(τ)]]`.
The checker proves `V̇ ≤ −2αV` for every nonlinearity in the sectors, hence
`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))` and convergence to `0` along every real motion whose
nonlinearities stay in their sectors at every time (`Cert.VerifiedCTSector.sq_le_inv`,
`Cert.VerifiedCTSector.tendsto_zero`; `Englib/Control/Sector/Continuous.lean`). Schema:
[`schemas/ctlti-sector.schema.json`](../schemas/ctlti-sector.schema.json). Python:
`sector_certificate(..., continuous=True)` searches the largest `α` (doubling, then bisection)
and chooses the largest exact `α` that works for the rounded `P` and `τ`. A negative `D2` now
means `α` too large, a sector too wide, or another `P` or `τ`.

**Fixed nonlinearities: the Popov criterion (`ctlti-popov`).** When each nonlinearity is a
fixed, continuous function of its input, `φᵢ(t) = fᵢ(yᵢ(t))` with `0 ≤ fᵢ(s) s ≤ kᵢ s²`
(sector `[0, kᵢ]`), the Lur'e–Postnikov function `V(x) = xᵀPx + 2 Σᵢ ηᵢ ∫₀^{yᵢ} fᵢ` proves
more than the circle criterion: for instance a spring with an extra nonlinear stiffness,
which a stiffness changing with time could destabilise. Fields: `A`, `B`, `C`, `k` (the
slopes), `P`, `epsilon`, `L1`, `D1`, `alpha`, `eta` (`ηᵢ ≥ 0`), `tau` (`τᵢ ≥ 0`), and `L2`,
`D2` factoring the Popov matrix
`[[−(AᵀP + PA) − 2αQ, −PB − AᵀCᵀN − Cᵀ T_k/2], [·, T − NCB − BᵀCᵀN]]`, with `N = diag(η)`,
`T = diag(τ)`, `T_k = diag(τᵢkᵢ)` and `Q = P + Cᵀ diag(ηᵢkᵢ) C`. The checker proves
`V̇ ≤ −2αV`, hence `x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} x(0)ᵀQx(0)` and convergence to `0` for every
such `f` (`Cert.VerifiedPopov.sq_le_inv`, `Cert.VerifiedPopov.tendsto_zero`;
`Englib/Control/Sector/Popov.lean`). Nothing is claimed for a nonlinearity that changes
with time or has memory. Schema:
[`schemas/ctlti-popov.schema.json`](../schemas/ctlti-popov.schema.json). Python:
`popov_certificate(A, B, C, slopes, P=None, eta=None, tau=None)`.

## Polynomial systems: sums of squares (`sos-lyapunov`)

A `sos-lyapunov` certificate claims that the polynomial system `ẋ = f(x)` (each `fⱼ` a
polynomial with fraction coefficients) has a polynomial Lyapunov function `V`. Polynomials are
lists of terms `{"c": rational, "e": [e₀, e₁, …]}` for `c·x₀^e₀·x₁^e₁⋯`. Schema:
[`schemas/sos-lyapunov.schema.json`](../schemas/sos-lyapunov.schema.json); definitions:
`Englib/Core/MvPoly.lean`, `Englib/Core/Dynamics/Lyapunov/SOS.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov/SOS.lean`.

| Field | Type | Meaning |
|---|---|---|
| `f` | `n` polynomials | the vector field, `ẋⱼ = f[j](x)` |
| `V` | polynomial | the Lyapunov function |
| `epsilon` | rational | `ε > 0` |
| `alpha` | rational | `α ≥ 0` |
| `z1`, `L1`, `D1` | monomials, `m₁ × m₁`, `m₁` | `V − ε|x|² = z1ᵀ Q1 z1` with `Q1 = L1·diag(D1)·L1ᵀ`, `D1 ≥ 0` |
| `z2`, `L2`, `D2` | monomials, `m₂ × m₂`, `m₂` | `−∇V·f − 2αV = z2ᵀ Q2 z2` with `Q2 = L2·diag(D2)·L2ᵀ`, `D2 ≥ 0` |

Both identities are checked coefficient by coefficient, exactly. The checker proves
`V(x(t)) ≤ e^{−2αt} V(x(0))` and `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for every motion defined for
all times (`Cert.VerifiedSOSLyapunov.sq_le`), and convergence to `0` when `α > 0`
(`Cert.VerifiedSOSLyapunov.tendsto_zero`); the verdict is `exponentially-stable` or, with
`α = 0`, `bounded`. Refusals name the first monomial whose coefficients differ, with both
values, or a negative `D1`/`D2`. The claims are global (for every state); a system that is
stable only near rest needs a local certificate, not yet available.

Python: `sos_lyapunov_certificate(f, degree=4, alpha=None)` with `f` a list of dicts
`{exponents: coefficient}`. It solves the coefficient identities exactly, removes the Gram
monomials that cannot carry a positive entry (Newton polytope, then the search itself), and
searches `P` and `Q2` with the pure-Python ellipsoid method; the rate `α` is then the largest
with `Q2 − 2αP ≽ 0`, exact. The search grows quickly with the number of states and the degree:
for larger systems, compute `V` and the Gram matrices with an SDP solver and write them in.

## Regions of attraction (`sos-region`)

A system that is not stable from every state (a softening spring, a pendulum) may be stable
near rest. A `sos-region` certificate has the fields of `sos-lyapunov` plus a level `level`
(`c`) and a multiplier `s = z3ᵀ Q3 z3` (`z3`, `L3`, `D3`, `D3 ≥ 0`), with

* `V − ε|x|² = z1ᵀ Q1 z1`,
* `−∇V·f − 2αV − s·(c − V) = z2ᵀ Q2 z2` (S-procedure: `V̇ ≤ −2αV` wherever `V ≤ c`).

Schema: [`schemas/sos-region.schema.json`](../schemas/sos-region.schema.json). The checker
proves that every motion with `V(x(0)) < c` stays in the region and obeys
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` (`Cert.VerifiedSOSRegion.sq_le`, `.tendsto_zero`); nothing is
claimed for other starts. Verdicts: `exponentially-stable-in-region`, `bounded-in-region`.

Python: `sos_region_certificate(f, alpha=None)`. `V = xᵀPx` solves `AᵀP + PA = −I` for the
linearisation `A` (exact), the largest level is found by doubling and bisection, and the
certificate uses `SOS_LEVEL_FRACTION` (9/10) of it so that the decay rate stays positive.
The region found is an estimate from inside: the true region of attraction may be larger.

## Polynomial maps in discrete time (`dt-sos-lyapunov`)

For `x[k+1] = f(x[k])` with `f` polynomial: fields `f`, `V`, `epsilon`, `rho` (`0 ≤ ρ ≤ 1`),
`level`, and three Gram forms (`z1`… `D3`) with

* `V − ε|x|² = z1ᵀ Q1 z1`,
* `ρV − V∘f − s·(c − V) = z2ᵀ Q2 z2`, `s = z3ᵀ Q3 z3`.

With `z3` empty there is no multiplier, the level plays no part and the claim is **global**.
`V∘f` is computed exactly by substitution, so its degree is `deg V × deg f`. Schema:
[`schemas/dt-sos-lyapunov.schema.json`](../schemas/dt-sos-lyapunov.schema.json); definitions:
`Englib/Core/Dynamics/Lyapunov/SOSDiscrete.lean`, `Englib/Cert/Core/Dynamics/Lyapunov/SOSDiscrete.lean`.
The checker proves `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε` for every motion (global) or every motion with
`V(x[0]) ≤ c` (`Cert.VerifiedDTSOS.sq_le`, `.tendsto_zero` when `ρ < 1`). Verdicts:
`exponentially-stable`, `bounded`, or the same with `-in-region`.

Python: `dt_sos_lyapunov_certificate(f, degree=2, region=False)`; with `region=True`, `V`
solves `AᵀPA − P = −I`. The pure-Python search is practical for one or two states and low
degrees (a two-state sampled system with a cubic term takes minutes): beyond that, compute
the Gram matrices with an SDP solver.

## Continuous time (`ctlti-lyapunov`)

A `ctlti-lyapunov` certificate claims that `ẋ = A x` is exponentially stable.
Schema: [`schemas/ctlti-lyapunov.schema.json`](../schemas/ctlti-lyapunov.schema.json);
authoritative definitions: `Englib/Core/Dynamics/Lyapunov/Continuous.lean`,
`Englib/Cert/Core/Dynamics/Lyapunov.lean`. The fields are those of
`dlti-lyapunov` with `alpha` instead of `rho`:

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"ctlti-lyapunov"` | required |
| `A` | `n × n` rationals | system matrix (for a controller: the closed loop) |
| `P`, `epsilon`, `L1`, `D1` | as above | `P − ε I = L1 · diag(D1) · L1ᵀ`, `D1 ≥ 0`, `ε > 0` |
| `alpha` | rational `α` | decay rate, `α > 0` |
| `L2`, `D2` | `n × n`, `n` | `−(Aᵀ P + P A) − 2α P = L2 · diag(D2) · L2ᵀ`, `D2 ≥ 0` |

**What it proves.** The certificate is checked over `ℚ` and transported to
`ℝ` (`CTLyapunovCert.Valid.map_rat`). For every real solution of `ẋ = A x`:

* `V(x(t)) ≤ e^{−2α(t−s)} V(x(s))` for `s ≤ t` (`Valid.decay`);
* `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0` (`Valid.sq_le`);
* for each state, the tighter `x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))`
  (`Valid.sq_le_inv`; `stateBoundFactors` in the output, as above);
* every component tends to `0` (`Valid.tendsto_zero`).

`examples/python/lyapunov_continuous.py` produces certificates: it solves
`AᵀP + PA = −I` exactly and uses `ε = 1/(2·trace P⁻¹)`,
`α = 1/(4·trace P)` and exact `LDLᵀ` factorisations. These choices always
work for a Hurwitz `A` but give a conservative `α`; you may supply your own
`P`, `ε`, `α`.

**Limits.** Exact linear model only: discretisation, saturation, delays,
the controller's implementation and model uncertainty are not covered.

**Error messages** are those of `dlti-lyapunov`, with
`alpha must be > 0` and `-(Aᵀ·P + P·A) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ`.

# Pipe network certificates

A `pipe-network` certificate claims a steady state of a water distribution
network. Schema: [`schemas/pipe-network.schema.json`](../schemas/pipe-network.schema.json);
authoritative definitions: `Englib/Civil/Hydraulic/PipeNetwork.lean`,
`Englib/Cert/Civil/Hydraulic/PipeNetwork.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"pipe-network"` | required |
| `pipes` | list of `{u, v, resistance}` | pipe from node `u` to node `v` (flow orientation), head loss `r Q \|Q\|`, `r > 0` |
| `reservoirs` | list of `{node, head}` | fixed-head nodes, at least one, distinct |
| `demands` | `n` rationals | water withdrawn at each node |
| `flows` | one rational per pipe | positive from `u` to `v` |
| `heads` | `n` rationals | hydraulic head at each node; `n` is the length of this list |
| `tolerance` | rational | bound on the energy residual of every pipe |
| `law` | `{name, version}` | optional: the head-loss law; default `quadratic` version 1 |

**Head-loss laws.** Each law gives the head lost as `r Q |Q|^e`:

| `law` | head loss | flow exponent |
|---|---|---|
| `quadratic` 1 (default) | `r Q \|Q\|` | 2 (Darcy–Weisbach with a fixed friction factor; Chezy–Manning) |
| `hazen-williams` 1 | `r Q \|Q\|^0.852` | 1.852 (Hazen–Williams) |

The flow exponents come from the US EPA *Draft EPANET 2.2 Users Manual* (August 2019),
section 3.1 "Pipes", Table 3.1. The resistance `r` comes from the pipe's length, diameter and
roughness, and is an input. An unknown name or version is refused, with the list of known laws.
A power such as `|Q|^0.852` is not a fraction, so the checker finds two fractions just below and
just above it, proves they are on each side with whole powers, and checks the head drop against
both.

Units must be coherent, e.g. heads in m, flows in m³/s, resistances in s²/m⁵
(Darcy–Weisbach: `r = 8 f L / (g π² D⁵)`).

**What is checked.** Continuity **exactly** at every junction (net outflow
through the pipes equals minus the demand), heads at reservoirs as given, and
`|H_u − H_v − h(Q)| ≤ tolerance` on every pipe, where `h` is the law's head loss. Looped networks have
irrational solutions in general, hence the tolerance; branched networks can
be certified with `tolerance = 0`.

**What it proves**, for the certified state, with any law:

* the reservoirs supply exactly the total demand (`Balanced.total_supply`);
* power balance, `Σ Q (H_u − H_v) = Σ H (supply − demand)` (Tellegen,
  `Balanced.power_balance`);
* on every pipe, the head drop is within the tolerance of the law's head loss
  (`VerifiedPipeNetwork.energy_within`, over the reals);
* so each pipe loses at least `Q h(Q) − tolerance · |Q|`, and `Q h(Q) ≥ 0`
  (`HeadLossLaw.flow_mul_drop_ge`, `HeadLossLaw.flow_mul_loss_nonneg`);
* the head drops along every pipe whose loss is more than the tolerance
  (`HeadLossLaw.drop_pos`).

**Large networks.** The balance at every node is computed in one pass over the pipes, with a
proof that it gives the same totals; 40,000 pipes take about 8 s (quadratic law) or 22 s
(Hazen–Williams).

It does not prove that the state is close to the exact solution of the
network equations (that needs a stability estimate of the equations), nor
anything about pressures, pumps, valves, minor losses or transients.
`examples/python/pipe_network.py` produces certificates: a Newton solve in
floating point, rational flows that satisfy continuity exactly on a spanning
forest of the reservoirs, and heads propagated exactly along it.

**Error messages**: shape errors as for other kinds;
`pipes[j].resistance must be > 0`, `pipes[j]: endpoints coincide`,
`reservoirs: at least one reservoir is needed`, `reservoirs[t]: node i repeated`,
`continuity fails at junction i: outflow …, demand …`,
`heads[i] differs from the head of reservoir i`,
`pipes[j]: the head drop is …, but the hazen-williams law (version 1) gives about … for the
flow …: off by about …, more than the tolerance …`, `law: "…" version … is not known; known
laws: …`.

# DC power flow certificates

A `dc-power-flow` certificate claims a DC power flow solution of a
transmission grid in which every line is within its thermal limit. Schema:
[`schemas/dc-power-flow.schema.json`](../schemas/dc-power-flow.schema.json);
authoritative definitions: `Englib/Electrical/Power/DCPowerFlow.lean`,
`Englib/Cert/Electrical/Power/DCPowerFlow.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"dc-power-flow"` | required |
| `lines` | list of `{u, v, susceptance, limit}` | line from bus `u` to bus `v`, susceptance `b > 0` and thermal limit (p.u.) |
| `slack` | bus index | reference bus, angle `0` |
| `injections` | `n` rationals | generation minus load at each bus (p.u.); the slack entry is ignored |
| `angles` | `n` rationals | bus voltage angles (rad); `n` is the length of this list |

**What is checked**, exactly: the slack angle is `0`; Kirchhoff's current
law at every other bus, with line flows `f = b (θ_u − θ_v)`; `|f| ≤ limit`
on every line. The DC model is linear, so exact rational solutions exist
and the certificate has no tolerance.

**What it proves**: the slack generator balances the other injections
(`Valid.slack_balance`), `Σ θ P = Σ f²/b ≥ 0` (`Valid.angle_power`), and
every line is within its limit (`VerifiedDCPowerFlow.within_limits`).

**N−1 security** (optional fields):

| Field | Type | Meaning |
|---|---|---|
| `emergencyLimits` | one rational per line | post-contingency limits (default: `limit`) |
| `contingencies` | one `{line, angles}` per line, each line exactly once | bus angles after the outage of `line` |

For every line `k`, the checker verifies that the angles are a valid power
flow with line `k` out of service (slack angle `0`, Kirchhoff's law with
line `k` carrying nothing) and that every other line is within its
emergency limit. Then the verdict is `n-1-secure` and
`VerifiedDCPowerFlow.n1Secure` proves `DCGrid.N1Secure`. An outage that
islands part of the grid has no valid post-contingency flow, so such a grid
cannot be certified. `dc_power_flow_certificate(grid, n1=True,
emergency_factor=...)` computes the states exactly or reports the first
failing outage.

**Generator outages** (optional fields):

| Field | Type | Meaning |
|---|---|---|
| `generators` | list of `{bus, output, participation, capacity}` | base output, participation factor `≥ 0` and capacity (p.u.) |
| `generatorContingencies` | one `{generator, angles}` per generator, each exactly once | bus angles after the outage of `generator` |

When generator `k` trips, each other generator `j` takes the share
`α_j / Σ_{l≠k} α_l` of its output (`DCGrid.redispatch`; the slack bus
absorbs the rest automatically). For every `k` the checker verifies a valid
power flow for the redispatched injections, every line within its emergency
limit, and every remaining generator within its capacity
(`DCGrid.GenSecure`); Lean also proves that the lost output is exactly
replaced (`sum_redispatch`). The base injections are taken as given: their
consistency with the generator outputs is the producer's responsibility.

**Limits.** The DC approximation itself: no losses, reactive power or voltage
magnitudes, no AC feasibility. N−1 covers single line outages with
unchanged injections and single generator outages with redispatch by
participation factors (no N−2, ramping limits, protection or dynamics).

**Error messages**: shape errors; `contingencies: expected one per line`,
`contingencies[t]: line k listed twice`,
`contingency of line k: the angles are not a valid post-contingency power flow`,
`contingency of line k: line j exceeds its emergency limit`;
`slack: bus i out of range`,
`lines[j].susceptance must be > 0`, `angles[i]: the slack angle must be 0`,
`Kirchhoff's current law fails at bus i: outflow …, injection …`,
`lines[j]: flow … exceeds the limit …`.

# Natural-frequency certificates

A `vibration-frequency` certificate claims that every natural circular
frequency `ω` of `M ẍ + K x = 0` satisfies `ω² ≥ λ`, i.e. every natural
frequency `f = ω / 2π ≥ √λ / 2π`. Schema:
[`schemas/vibration-frequency.schema.json`](../schemas/vibration-frequency.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Linear.lean`,
`Englib/Cert/Mechanical/Vibration/Frequency.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"vibration-frequency"` | required |
| `M`, `K` | `n × n` rationals | mass and stiffness matrices (coherent units, e.g. kg and N/m) |
| `lambda` | rational `λ` | claimed lower bound on every `ω²` (rad²/s²) |
| `epsilon`, `L0`, `D0` | rational, `n × n`, `n` | `M − ε I = L0 · diag(D0) · L0ᵀ`, `ε > 0`, `D0 ≥ 0` (mass positive definite) |
| `L`, `D` | `n × n`, `n` | `K − λ M = L · diag(D) · Lᵀ`, `D ≥ 0` |

**What it proves**: `λ xᵀ M x ≤ xᵀ K x` for every `x` (Rayleigh bound), and
for every real mode `K φ = μ M φ`, `φ ≠ 0`: `λ ≤ μ = ω²`
(`VerifiedFrequency.le_of_mode`).

**Two-sided bound** (optional `trialVector` `φ`, `φᵀ M φ > 0`): the checker
computes `μ = R(φ) = φᵀ K φ / φᵀ M φ` exactly, and Lean proves that `λ` and every
other Rayleigh lower bound are at most `μ` (`VerifiedFrequency.bound_le_upper`).
By the classical Rayleigh–Ritz theorem (**not formalised** in Englib), the
smallest `ω²` is the greatest Rayleigh lower bound, hence
`ω₁² ∈ [λ, μ]` and `T₁ ∈ [2π/√μ, 2π/√λ]`. `frequency_certificate(M, K,
trial_iterations=4)` adds a trial vector from exact inverse iteration.

`examples/python/vibration.py` produces certificates: the largest `λ` with
`K − λ M` positive definite, found by bisection with exact `LDLᵀ`
factorisations, rounded down.

**Limits.** Linear model with exact matrices; the bound concerns the model,
not the built structure (mass and stiffness modelling errors are not
covered), and says nothing about response amplitudes or damping.

**Error messages**: shape errors; `epsilon must be > 0`, `D0[i] is negative`,
`D[i] is negative`, `M - epsilon·I ≠ L0·diag(D0)·L0ᵀ`,
`K - lambda·M ≠ L·diag(D)·Lᵀ`.

# Vibration-decay certificates

A `vibration-decay` certificate claims that every free vibration of
`M ẍ + C ẋ + K x = 0` decays at least like `e^{−α t}`. Schema:
[`schemas/vibration-decay.schema.json`](../schemas/vibration-decay.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Decay.lean`,
`Englib/Cert/Mechanical/Vibration/Decay.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"vibration-decay"` | required |
| `M`, `C`, `K`, `Minv` | `n × n` rationals | mass, damping, stiffness, and `M⁻¹` (checked: `Minv · M = I`) |
| `P`, `epsilon`, `alpha`, `L1`, `D1`, `L2`, `D2` | as for `ctlti-lyapunov`, size `2n` | Lyapunov certificate for `A = [[0, I], [−M⁻¹K, −M⁻¹C]]`, state `(x, ẋ)` with displacements first |

**What it proves** (`VerifiedDecay.sq_le`): for every real free vibration,
every displacement satisfies `x_i(t)² ≤ e^{−2αt} V(z(0)) / ε` for `t ≥ 0`
(velocities likewise, `decay_vel_sq_le`), and the structure comes to rest.

`examples/python/vibration_decay.py` produces certificates with the energy
weighting `Q = blockdiag(K, M)` and the largest certifiable `α`, within a
few percent of the true decay rate of the slowest mode.

**Error messages**: shape errors; `Minv · M ≠ I`, `epsilon must be > 0`,
`alpha must be > 0`, `P - epsilon·I ≠ L1·diag(D1)·L1ᵀ`,
`-(AᵀP + PA) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ for A = …`.

# Forced-vibration certificates

A `forced-vibration` certificate claims the steady-state response of
`M ẍ + C ẋ + K x = F cos(Ω t)` and a bound on every displacement amplitude.
Schema: [`schemas/forced-vibration.schema.json`](../schemas/forced-vibration.schema.json);
authoritative definitions: `Englib/Mechanical/Vibration/Forced.lean`,
`Englib/Cert/Mechanical/Vibration/Forced.lean`.

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"forced-vibration"` | required |
| `M`, `C`, `K` | `n × n` rationals | mass, damping and stiffness matrices |
| `F` | `n` rationals | load amplitude |
| `omega` | rational `Ω` | excitation circular frequency (rad/s) |
| `a`, `b` | `n` rationals | response `x(t) = a cos(Ω t) + b sin(Ω t)` |
| `amplitudeLimits` | `n` rationals `A ≥ 0` | required bound on each displacement |

**What is checked**, exactly: `(K − Ω² M) a + Ω C b = F`,
`(K − Ω² M) b − Ω C a = 0`, and `a_i² + b_i² ≤ A_i²` for every `i`. The
steady-state equations are linear, so for rational data the response is
rational and the check has no tolerance.

**What it proves**, over `ℝ`: `x` solves the equation of motion at every
time (`VerifiedForced.isForcedSolution`) and `|x_i(t)| ≤ A_i` for all `t`
(`VerifiedForced.abs_le`). Any other solution differs from `x` by a free
vibration, whose energy never increases with dissipative damping
(`IsForcedSolution.sub`, `energy_antitone`).

`examples/python/forced_vibration.py` produces certificates
(`forced_vibration_certificate` solves the `2n × 2n` system exactly).

**Limits.** One harmonic load and its steady state; linear viscous damping;
the model, not the built structure. Transients are covered only through the
energy argument above.

**Error messages**: shape errors;
`(K - Ω²M)·a + Ω·C·b ≠ F: a, b are not the steady-state response`,
`(K - Ω²M)·b - Ω·C·a ≠ 0: …`, `degree of freedom i: amplitude exceeds amplitudeLimits[i]`.

# Static-equilibrium certificates

A `static-equilibrium` certificate claims that applied loads and support
reactions balance: the form of the global equilibrium check of a 3D frame
load combination. Schema:
[`schemas/static-equilibrium.schema.json`](../schemas/static-equilibrium.schema.json);
authoritative definitions: `Englib/Mechanical/Statics/Wrench.lean`,
`Englib/Cert/Mechanical/Statics/Equilibrium.lean`.

| Field | Type | Meaning |
|---|---|---|
| `applied`, `reactions` | lists of `{point, force, moment}` (3 rationals each; `moment` defaults to 0) | wrenches: nodal loads, resultants of member loads (at the load centroid), support reactions |
| `forceTolerance`, `momentTolerance` | rationals | bounds on each component of `Σ F` and of `Σ (p × F + M)` about the origin |

**What it proves** (`VerifiedEquilibrium.abs_momentAbout_le`): the moment
about **any** point `A` is within `τ_M + (|A₀| + |A₁| + |A₂|) τ_F` per axis;
with zero tolerances, it vanishes about every point. Floating-point solver
results enter through exact conversion, with the residual as tolerance
(`static_equilibrium_certificate`).

**Limits.** Rigid-body statics only: no check of the internal forces, the
deformations, or the load model.

**Error messages**: shape errors; `force balance fails along X: |ΣF| = … > …`,
`moment balance about the origin fails about Y: |ΣM| = … > …`.

# Multiplication factor certificates

A `k-eff-bounds` certificate brackets `k` in the discrete criticality problem
`F φ = k M φ`. Schema:
[`schemas/k-eff-bounds.schema.json`](../schemas/k-eff-bounds.schema.json);
authoritative definitions: `Englib/Resources/Nuclear/KEff.lean`,
`Englib/Cert/Resources/Nuclear/KEff.lean`.

| Field | Type | Meaning |
|---|---|---|
| `loss`, `production` | square matrices of rationals | `M` (leakage, absorption, scattering), `F` (fission) |
| `importance` | rationals | `w`, an approximate adjoint flux |
| `lower`, `upper` | rationals | bracket of `k` |

**What it proves** (`VerifiedKEff.mem_Icc`): every real non-negative, non-zero
flux that solves the problem has its `k` in the bracket. A poor `w` only makes
the bracket wider.

**Limits.** The discrete model only: mesh, cross sections and geometry are not
covered. Existence of a non-negative flux is not proved.

**Error messages**: shape errors, `weighted loss … is not positive`, `lower
bound … not proved`, `upper bound … not proved`.

# Validation certificates

A `k-eff-validation` certificate gives a program, its benchmarks with their
parameters, and a calculation. Schema:
[`schemas/k-eff-validation.schema.json`](../schemas/k-eff-validation.schema.json);
authoritative definitions: `Englib/Core/Validity.lean`,
`Englib/Resources/Nuclear/Validation.lean`,
`Englib/Cert/Resources/Nuclear/Validation.lean`.

| Field | Type | Meaning |
|---|---|---|
| `program`, `library` | strings | validated program and nuclear data, with versions |
| `benchmarks` | list of `measured`, `uncertainty`, `calculated`, `parameters` | experiments and their calculation |
| `application` | `program`, `library`, `parameters`, `calculated`, `uncertainty`, `margin` | the calculation to accept |

**Range.** It is computed from the benchmarks: every parameter of the
application must lie between two of them, and no parameter may be left out.
Another program or library is refused. **Out of range there is no proof.**

**What it proves** (`VerifiedValidation.keffTrue_lt_one`): the real `k` is below `1`, if evidence
shows that in range the code errs no more than on the benchmarks.

**Limits.** One parameter at a time: unusual combinations and gaps between
benchmarks are not detected. Unrecorded parameters cannot be checked.

**Error messages**: shape errors, `out of range: …`, `uncertainty is less than the worst
bias …`, `k with uncertainty is not below 1 …`.

# Core cooling certificates

A `core-cooling` certificate gives `cladding` (°C), `oxidation` and `hydrogen`
(fractions), with `country` and `law`. Schema:
[`schemas/core-cooling.schema.json`](../schemas/core-cooling.schema.json); definitions:
`Englib/Resources/Nuclear/CoreCooling.lean`,
`Englib/Cert/Resources/Nuclear/CoreCooling.lean`. Transcribed so far: `US`,
`10-cfr-50.46-v1` (a regulation), and `FR`, `technical-guidelines-2000-surge-line-v1` (a
guide, for one accident, whose limits are strict: 1200 °C is refused). Coolable geometry and long-term cooling remain evidence; the calculation
itself is not checked.

# Beam certificates

A `beam` certificate gives, in consistent units, `support` (`"simple"`: two supports, point load
at mid span; `"cantilever"`: held at one end, point load at the other), `span`, `uniform` (load
per unit length), `point`, `modulus` (Young), `inertia`, `fibre` (distance from the axis to the
farthest fibre), and the limits `stress` and `deflection`. The checker computes the bounds
itself. Schema: [`schemas/beam.schema.json`](../schemas/beam.schema.json); definitions:
`Englib/Civil/Beam/Design.lean`, `Englib/Cert/Civil/Beam/Design.lean`.

**What it proves** (`VerifiedBeam.simple`, `VerifiedBeam.cantilever`): in Euler-Bernoulli theory,
stress and deflection are within the limits along the beam (on half of it for `"simple"`, the
other half being symmetric). Not checked: shear, sideways and local buckling, supports.

**Steel profiles by name.** Instead of `inertia` and `fibre`, give `"profile": "IPE 240"`.
Englib knows IPE 80–600, HEA 100–1000 and HEB 100–1000. It takes the section from its
catalog, in mm, so give the other values in N and mm.
- A beam that fails gets the lightest profile of its series that passes: `Fix: use IPE 220
  (26.2 kg/m)`.
- A beam that passes is told of a lighter one that would also pass: `IPE 300; a lighter
  profile that also passes: IPE 220 (26.2 kg/m instead of 42.2)`.
- Either way, a lighter profile of another series is named too: `Fix: use HEB 160
  (42.6 kg/m); lighter in another series: IPE 220 (26.2 kg/m)`. A wide flange can still be
  the better choice (less height, sideways stability), which this check does not weigh.

# Frame certificates

A `frame` certificate gives `coords` (two per node), `loads` and `reactions` (per node:
horizontal force, vertical force, anticlockwise moment), `supports` (`node` and three flags
`restrained`) and `members`. A member goes from node `u` to node `v`; `fx`, `fy` and `ms` are the
forces and moment acting on it at `u`, and `me` the moment at `v`. Its strengths are `axial`,
`shear` and `bending`; `bound` is a bound of its axial force, which is checked. Schema:
[`schemas/frame.schema.json`](../schemas/frame.schema.json); definitions:
`Englib/Civil/Frame/Equilibrium.lean`, `Englib/Cert/Civil/Frame/Equilibrium.lean`.

**What it proves** (`VerifiedFrame.strength`): members and nodes are in exact equilibrium, and
everywhere in every member `|N| / axial + |M| / bending ≤ 1` and `|V| ≤ shear`. Not checked:
that the state is the elastic one, buckling, deflections, joints, second-order effects. For
ductile frames, the static theorem of plasticity is the evidence that links an equilibrium
within the strength to the real frame.

# Cross-section certificates

A `polygon-section` certificate gives `outer`, the corners `(y, z)` of the outer ring
(anticlockwise), `holes` (each a ring of corners, clockwise; may be empty or left out), and the
claimed `area`, `centroid` (`[c_y, c_z]`), `Iy = ∫ (z − c_z)²`, `Iz = ∫ (y − c_y)²` and
`Iyz = ∫ (y − c_y)(z − c_z)`; optionally `Wy = Iy / max |z − c_z|` and `Wz = Iz / max |y − c_y|`
(largest distances over the corners). Schema:
[`schemas/polygon-section.schema.json`](../schemas/polygon-section.schema.json); definitions:
`Englib/Core/PolygonSection.lean`, `Englib/Cert/Core/PolygonSection.lean`.

The checker computes every value exactly, as sums over the edges of the moments of the triangle
each edge makes with the origin, and compares. It also checks, exactly, that each ring is simple
(no edge of zero length, no two edges crossing or touching except where they follow each
other, no edge turning straight back), that no two rings touch, that every corner of every hole
is inside the outer ring and outside the other holes, and that the rings turn the right way.

**What it proves** (`VerifiedPolygonSection.Iy_eq`, `Iz_eq`, `Iyz_eq`): the claimed values are
the moments of the section moved so that its centroid is at the origin; the sums do not depend
on the point the triangles are drawn from (`PolygonSection.fanMoments_indep`) and obey the
parallel axis laws (`fanMoments_translate`). Evidence: the corners are those of the real
section; that the sums are the integrals over the region is Green's theorem, and that a simple
ring bounds one region is the Jordan curve theorem (standard mathematics, not proved here).

**Messages** give the exact value: `Iy (∫ (z − c_z)²): the certificate says 17537408/3, but the
corners give exactly 5881472`; `outer: edges 1 (from (150, 0)) and 3 (from (150, 100)) cross or
touch`.

# Space frame certificates

A `space-frame` certificate gives `coords` (three per node), `loads` and `reactions` (per node:
force along x, y, z, then moment about x, y, z, right-handed), `supports` (`node` and six flags
`restrained`) and `members`. A member goes from node `u` to node `v`; `f` and `ms` are the force
and moment vectors acting on it at `u`, and `me` the moment at `v` (global axes; the force at `v`
is `−f`). `orient` is its second axis `e₂`, perpendicular to it (for an I-section, along the
web: then `e₂` is the weak axis); its third axis is `e₃ = d × e₂`, with `d` from `u` to `v`. Its
strengths are `axial`, `shear2`, `shear3`, `torsion`, `bending2` and `bending3` (about `e₂` and
`e₃`); `boundN`, `bound2` and `bound3` bound its axial force and its bending moments at both
ends, and are checked. Schema: [`schemas/space-frame.schema.json`](../schemas/space-frame.schema.json);
definitions: `Englib/Civil/Frame/Space.lean`, `Englib/Cert/Civil/Frame/Space.lean`.

The axes are not of length one, so that everything stays exact: a component along `e` is
`v · e / |e|`, and the checker compares squares. Python's `space_frame_certificate` computes the
elastic state, or takes another program's member end forces (`forces=`), and makes every member
and node balance exactly before writing the certificate.

**What it proves** (`VerifiedSpaceFrame.strength`, `force`, `moment`): members and nodes are in
exact equilibrium (six components each); loads and reactions balance; and everywhere in every
member `|N| / axial + |M₂| / bending2 + |M₃| / bending3 ≤ 1`, `|V₂| ≤ shear2`, `|V₃| ≤ shear3`
and `|T| ≤ torsion`. Not checked: that the state is the elastic one, that the linear interaction
is safe for the section, buckling (of members, lateral-torsional, local), warping, deflections,
joints, second-order effects. For ductile frames, the static theorem of plasticity is the
evidence that links an equilibrium within the strength to the real frame.

**Messages** name the member and what fails, with a fix: `members[8]: the bending moment about
e3 at its start is up to about 17.049, but bound3 is 1. Fix: bound3 of at least 17.049`; a node
or member that does not balance is named with the direction and the difference.

# Pump certificates

A `pump` certificate gives, in consistent units, the pump curve `shutoff - fall Q²`, the head
asked by the pipes `static + loss Q²`, their largest errors `curveError` and `pipeError`, the
suction side (`suction`, `suctionLoss`, `required`, `margin`), `weight` (of the fluid, per unit
volume), `efficiency`, `motor` (power), the bracket `lo`, `hi` of the flow, and `tests` and
`conditions` (lists of named parameters). Schema:
[`schemas/pump.schema.json`](../schemas/pump.schema.json); definitions:
`Englib/FluidThermal/Fluid/Pump.lean`, `Englib/Cert/FluidThermal/Fluid/Pump.lean`.

**Range.** `lo` and `hi` are compared with the parameter `flow` of the tests. Every other
parameter of the tests (such as the speed) must be given as a condition.

**What it proves** (`VerifiedPump.flow_mem`, `power_le`, `Pump.suction_ok`): the flow lies between
`lo` and `hi`, the suction head is enough there, and the motor is strong enough. Evidence: the
head falls with the flow, the pipes ask for more with more flow, and the errors at the two ends.

# Heat exchanger certificates

A `heat-exchanger` certificate gives `arrangement` (`"parallel"` or `"counter"`), `hotFlow` and
`coldFlow` (mass flow times heat capacity), `conductance` (dirt included), `hot` and `cold` (inlet
temperatures), `needed` (heat), `tests` and `conditions`. Schema:
[`schemas/heat-exchanger.schema.json`](../schemas/heat-exchanger.schema.json); definitions:
`Englib/FluidThermal/Heat/HeatExchanger.lean`,
`Englib/Cert/FluidThermal/Heat/HeatExchanger.lean`.

**Range.** Flows and inlet temperatures are always compared with the tests.

**What it proves** (`VerifiedHeatExchanger.needed_le_heat`): at least `needed` heat passes, for
every conductance at least the stated one. The bound uses the geometric mean of the temperature
differences, so a need very close to the exact heat can be refused.

# Circuit certificates

A `circuit` certificate gives `ground` (the node with voltage zero), `branches` and `nodes`. A
branch goes from `u` to `v` with resistance `r > 0`, reactance `x` (positive for a coil, negative
for a capacitor), a voltage source `eRe`, `eIm` pushing current from `u` to `v`, the current `iRe`,
`iIm` and its `limit`. A node has the current fed in from outside `jRe`, `jIm`, the voltage `vRe`,
`vIm` and its `limit`. Pairs are real and imaginary parts; all values are peak values. In direct
current, reactances and imaginary parts are zero. Schema:
[`schemas/circuit.schema.json`](../schemas/circuit.schema.json); definitions:
`Englib/Electrical/Circuits/Network.lean`, `Englib/Cert/Electrical/Circuits/Network.lean`.

**What it proves** (`VerifiedElectricCircuit.abs_current_le`, `voltage_le`): in every real solution
of Kirchhoff's and Ohm's laws, currents (at every moment) and voltages are within their limits.
Not checked: that the parts are linear and have the stated values, switching on, other frequencies.

**From SPICE.** `spice_circuit_certificate` reads a SPICE netlist with resistors, inductors,
capacitors and independent voltage and current sources. It solves the circuit exactly and writes
this certificate. Every branch needs a resistance, so an inductor, capacitor or voltage source
must give its series resistance with the LTspice keyword `Rser=`.
- `"dc"` analysis: inductors become shorts, capacitors are left out (open), sources use their
  `DC` value.
- `("ac", f)` analysis: sources use their `AC` value at the frequency `f`. The reactances are
  rounded to fractions (π to 15 digits), and the proof is about those reactances.
- Refused, with the reason: diodes, transistors, sub-circuits, controlled sources and `.param`.

Example: [`spice_filter.py`](../examples/python/spice_filter.py), a voltage divider in DC and an
RC low-pass filter at 1 kHz.

# Fatigue certificates

A `fatigue` certificate gives the curve (life `constant / S ^ slope` at the stress range `S`), the
`limit` of the damage, the `history` (a list of `stress` range and number of `cycles`), `tests` and
`conditions`. Schema: [`schemas/fatigue.schema.json`](../schemas/fatigue.schema.json); definitions:
`Englib/Materials/Fatigue.lean`, `Englib/Cert/Materials/Fatigue.lean`.

**Range.** Every stress range of the history is compared with the parameter `stress` of the tests.

**What it proves** (`VerifiedFatigue.damage_le`): the sum of cycles over lives is within the limit.
That this rule and this curve are right for the part is evidence.

# Pipe loss certificates

A `pipe-loss` certificate gives, in consistent units, `friction` (upper bound of the Darcy friction
factor), `length`, `diameter`, `roughness` (size of the bumps), `speed`, `viscosity` (kinematic),
`gravity`, `allowed` (head loss), `tests` and `conditions`. Schema:
[`schemas/pipe-loss.schema.json`](../schemas/pipe-loss.schema.json); definitions:
`Englib/FluidThermal/Fluid/Turbulent.lean`, `Englib/Cert/FluidThermal/Fluid/Turbulent.lean`.

**Range.** The parameters `reynolds` and `roughness` (relative to the diameter) of the tests are
always compared with the values computed from the data.

**What it proves** (`VerifiedPipeLoss.loss_le`): the head loss is at most `allowed`, if evidence
shows that in range the friction factor is at most `friction`.

# Drift certificates

A `drift` certificate gives the matrix `A` of `x[k+1] = A x[k] + w[k]`, the tolerance
`spread` of each entry, the largest `disturbance` and `start`, a claimed `box` and the `limit`. Schema: [`schemas/drift.schema.json`](../schemas/drift.schema.json);
definitions: `Englib/Control/Drift.lean`, `Englib/Cert/Control/Drift.lean`.

**What it proves**: no state ever goes beyond `limit`, for every matrix within the tolerance (it
may change at every step) and every disturbance within its bound. Nothing is claimed between steps.

# Footing certificates

A `footing` certificate gives `width` (direction of the moment), `length`, `load`, `moment`, the
allowed `pressure`, `layers` (`thickness`, `stiffness`: lower bound) and the allowed `settlement`. Schema: [`schemas/footing.schema.json`](../schemas/footing.schema.json);
definitions: `Englib/Civil/Geotech/Footing.lean`, `Englib/Cert/Civil/Geotech/Footing.lean`.

**What it proves**: the pressure is nowhere negative nor above `pressure`; the settlement is at most
`settlement` if no layer gets more than the largest pressure of the footing.

# Heat loss certificates

A `heat-loss` certificate gives `room` and `cold` temperatures, the loss per degree `extra` of
joints and air changes, `heating`, the lowest surface temperature `dew`, and `walls` (`area`,
resistances `inside` and `outside` of the air, `layers`). Schema: [`schemas/heat-loss.schema.json`](../schemas/heat-loss.schema.json);
definitions: `Englib/Building/HeatLoss.lean`, `Englib/Cert/Building/HeatLoss.lean`.

**What it proves**: whenever it is no colder outside than `cold`, the loss is at most `heating` and
every inside surface is at least at `dew`.

# Flash certificates

A `flash` certificate gives the fractions `z` of a feed, the equilibrium numbers `k`, and a bracket
`lo`, `hi` of the share of vapour. Schema: [`schemas/flash.schema.json`](../schemas/flash.schema.json);
definitions: `Englib/Chemical/Flash.lean`, `Englib/Cert/Chemical/Flash.lean`.

**What it proves**: a split into vapour and liquid exists, and every split lies in the bracket.

# Storage certificates

A `storage` certificate gives the efficiencies `into` and `out` of a battery, its energies `start`,
`reserve` and `capacity`, the limits `maxCharge`, `maxDischarge`, `maxBought` per step, and `hours`
(`solar`, `demand`, `bought`, `charge`, `discharge`). Schema: [`schemas/storage.schema.json`](../schemas/storage.schema.json);
definitions: `Englib/Electrical/Power/Storage.lean`, `Englib/Cert/Electrical/Power/Storage.lean`.

**What it proves**: the demand is met at every step if the forecasts are cautious; the battery stays
between reserve and capacity, and ends at least as full as it started.

# Tolerance certificates

A `tolerance` certificate gives
`parts` (`weight`, `nominal`, `tolerance`), `low` and `high`.
Schema: [`schemas/tolerance.schema.json`](../schemas/tolerance.schema.json); definitions: `Englib/Core/Uncertainty.lean`,
`Englib/Cert/Core/Uncertainty.lean`.

**What it proves**: a weighted sum of parts with tolerances stays within limits.

# Formula case table certificates

A `formula-cases` certificate gives `inputs` (the domain: `name`, `lo`, `hi` of each) and
`cases`: each with an optional `name`, conditions `when` (each on one `input`, by number, with a
lower end `gt` or `ge` and an upper end `lt` or `le`; all must hold), a `formula` (written as
for `robust`) and optional limits `low` and `high`. Optional claims: `monotone` (an `input`, a
`direction` `"increasing"` or `"decreasing"`, and the `cases` it is claimed for, default all)
and `joins` (two cases `between`, an `input`, the value `at` which they meet and a
`tolerance`). `split` bounds how many times ranges may be cut in two (default 12). Schema:
[`schemas/formula-cases.schema.json`](../schemas/formula-cases.schema.json); definitions:
`Englib/Core/CaseTable.lean`, `Englib/Cert/Core/FormulaCases.lean`.

The *region* of a case is the domain cut by its conditions, ends included.

**What it proves**:
- `VerifiedFormulaCases.unique`: **exactly one case applies at every real point of the
  domain** (no gap, no overlap). The check is exact: on each input it takes the ends of the
  conditions and the midpoints between them, and counts the cases at each combination; a
  theorem (`CaseTable.existsUnique_of_partitionOk`) shows these points stand for all the others.
- `range`: each formula has a range on its region, so no divisor range contains 0 and no square
  root or logarithm is taken of a range that goes below 0 there; `limits`: it stays within
  `low` and `high`.
- `strictMono`: each formula named strictly increases (decreases) with the input along every
  segment of its region, from the range of its derivative.
- `join`: where the two cases meet, `|f_a − f_b| ≤ tolerance` at every point of the face (both
  regions, with the input at the value given). A tolerance of 0 proves continuity there.

Evidence: that the cases and formulas are a faithful copy of the rule (Englib never transcribes
a code's rules; a qualified person reviews the copy), and that the domain covers the real cases.

**Messages** name the point or the case: `no case applies at slenderness = 0.2, imperfection =
0.2: the table has a gap`; `cases 0 (stocky) and 1 (slender) both apply at slenderness = 0.2,
…: they overlap`; `join of stocky and slender at slenderness = 0.2: the formulas differ by 1/20
(about 0.05), beyond the tolerance ± 0`.

# Modal combination certificates

A `modal-combination` certificate gives a `rule` (`"srss"` or `"cqc"`), for CQC a `damping`
ratio (the same for every mode) and the `frequencies` of the modes (any unit: only ratios
matter), and `responses`: for each quantity, an optional `name`, its `peaks` in each mode (with
their signs) and claimed bounds `upper` and `lower` (default 0) of the combined value. Schema:
[`schemas/modal-combination.schema.json`](../schemas/modal-combination.schema.json); definitions:
`Englib/Core/ModalCombination.lean`, `Englib/Cert/Core/ModalCombination.lean`.

SRSS is `√(Σ rᵢ²)`. CQC is `√(Σᵢ Σⱼ ρᵢⱼ rᵢ rⱼ)` with Der Kiureghian's correlation (A. Der
Kiureghian, Earthquake Engineering and Structural Dynamics 9 (1981) 419–435)
`ρ = 8 ζ² (1 + β) β^{3/2} / ((1 − β²)² + 4 ζ² β (1 + β)²)`, `β = ωⱼ / ωᵢ`. The values are
irrational, so a certificate claims an interval. For CQC the checker brackets `√β` between
rationals (squares compared exactly), rounds each `ρ` outward to `10⁻¹²`, and takes the upper
bound of `ρ` where `rᵢ rⱼ ≥ 0` and the lower one elsewhere.

**What it proves** (`VerifiedModalCombination.mem`): `lower ≤ value ≤ upper`, the value being
the real SRSS or CQC combination. Also proved: `ρ(1) = 1`, `0 ≤ ρ ≤ 1`, and `ρ` is the same for
`β` and `1/β` (checks that the formula was copied right). Evidence: the peaks of each mode
(from a response spectrum), and that the rule estimates the peak of the total response (random
vibration theory). Close modes make SRSS wrong in both directions; CQC is then the rule to use.

**Messages** give the value: `responses[0] (base shear (kN)): the CQC value can be up to about
1725.112413, above the claimed upper 1296.14944`.

# Reinforced concrete interaction certificates

An `rc-interaction` certificate gives `concrete` (`fc`, `strainPeak`, `strainUltimate`,
`exponent`: the parabola-rectangle law `σ = fc (1 − (1 − ε/strainPeak)^exponent)` up to
`strainPeak`, then `fc`, no tension), `steel` (`fy`, `modulus`, `strainUltimate`: elastic, then
plastic at `± fy`), `layers` of concrete (`top`, `bottom`, `width`: depths from the top; a T- or
I-shape is several layers), `bars` (`depth`, `area`), `reference` (the depth about which moments
are taken) and `points`: planes of strain `ε(d) = strainTop + slope · d` (shortening positive)
with the claimed axial force `N` (compression positive) and moment `M` (positive when the top
is compressed more). Schema: [`schemas/rc-interaction.schema.json`](../schemas/rc-interaction.schema.json);
definitions: `Englib/Civil/Concrete/Interaction.lean`,
`Englib/Cert/Civil/Concrete/Interaction.lean`.

The checker computes `N` and `M` exactly, with closed forms of the integrals of the law, and
compares; it checks that every concrete strain is at most `strainUltimate` (at the top and bottom
of each layer, hence everywhere) and every bar's strain within `± strainUltimate` of the steel.

**What it proves** (`VerifiedRCInteraction.axial_eq`, `moment_eq`, `strain_le`): each claimed
`N` is `Σ width ∫ σ(ε(d)) dd` over the layers plus the forces of the bars, and each `M` is
`Σ width ∫ σ(ε(d)) (reference − d) dd` plus the moments of the bars: integrals over the real
numbers, proved equal to the closed forms (fundamental theorem of calculus with one-sided
derivatives at the law's kinks, then a change of variables). Evidence: the laws and their
numbers (from a code or tests), plane sections, no slip of the bars, no tension in the concrete;
the concrete where the bars are is not subtracted; a code's rules on the planes of strain (for
example in uniform compression) are not applied.

**Messages** give the exact value: `points[0]: N: the certificate says 816000, but this plane of
strain gives exactly 5780000/7 (about 825714.285714)`; `points[0]: the concrete strain at the top
of layers[0] is 0.0042, above strainUltimate 0.0035`.

# Concrete section certificates

A `concrete-section` certificate gives
`width`, `depth`, `steel`, `yield`, `modulus`, `stress`, `ratio`, `strain`, `moment`.
Schema: [`schemas/concrete-section.schema.json`](../schemas/concrete-section.schema.json); definitions: `Englib/Civil/Concrete/Section.lean`,
`Englib/Cert/Civil/Concrete/Section.lean`.

**What it proves**: a reinforced concrete section carries a moment and its steel yields first (no standard is checked).

# Circuit-topology certificates

A `circuit-topology` certificate lists the parts and cables of an electrical one-line diagram or
wiring diagram, as exported from the drawing or model. The checker never sees the drawing.
Schema: [`schemas/circuit-topology.schema.json`](../schemas/circuit-topology.schema.json);
definitions: `Englib/Electrical/Power/CircuitTopology.lean`,
`Englib/Cert/Electrical/Power/CircuitTopology.lean`.

- `nodes`: `{id, type}`, where `type` is `source` (a supply, transformer or generator), `bus`,
  `device` (a breaker or fuse, with its rated current `rating`, A) or `load` (with its design
  current `current`, A).
- `cables`: `{id, from, to, rating}`, with the current rating of the cable (A) for the way it is
  laid. `"open": true` marks a normally open tie, which is left out.

**What the checker tests**, exactly, with fractions:
- starting from the sources, each cable feeds one new part. A cable between two parts that are
  already fed closes a **loop**, and is refused. A part that no cable reaches is **not fed**;
- with the cables that touch a breaker or fuse cut, no load can be reached from a source
  (every load is **protected**);
- the current in each cable, taken as the sum of the design currents of all the loads it feeds,
  is at most its rating; each breaker or fuse is rated at least the current through it; and each
  cable is rated at least the nearest breaker or fuse upstream of it, so that device can
  protect it.

**What it proves**: every load is fed and protected (`fed`, `protection`). For any currents that
obey Kirchhoff's current law at every part, with each load drawing at most its design current
(as real or complex numbers, so for AC with any phase angles), every cable and device stays
within its rating (`within_ratings`). The key step: in a network with no loop, the current in a
cable is at most the sum of the loads it feeds (`Topo.Net.current_le`). With a loop, currents
can circulate, and no such bound follows from the loads.

**Not checked**: that the diagram was read correctly (the extraction step); the design currents
and the ratings (they depend on how each cable is laid); how fast a device trips on overload or
short circuit; and loops that are meant to be there (ring mains). The rule "each cable rated at
least the nearest device upstream" is a common design rule; no standard is quoted or checked
(see `references/HELP_NEEDED.md` for the standard to cite). A cable between a source and its
first device is protected by the supply, which is not checked here.

The Python producer is `circuit_topology_certificate`. `cable_currents` gives the current in
each cable, and `cables_from_topology` turns them into a `cables` certificate, so the voltage
drop is checked with the same currents. Example:
[`circuit_topology_building.py`](../examples/python/circuit_topology_building.py): the supply of
a small workshop. The refused versions have a loop, a load before the main breaker, a thin
cable behind a big breaker, an overloaded cable, a breaker too big for its cable, and a load
with no cable.

# Dimension-chain certificates

A `dimension-chain` certificate lists the dimensions of a part or a plan along one direction, as
exported from a drawing or a CAD model. The checker never sees the drawing itself. Schema:
[`schemas/dimension-chain.schema.json`](../schemas/dimension-chain.schema.json); definitions:
`Englib/Manufacturing/DimensionChain.lean`, `Englib/Cert/Manufacturing/DimensionChain.lean`.

- `features`: names of faces, edges or hole centres. The first one is the **datum**.
- `dimensions`: `{id, from, to, nominal, lower, upper}`. The position of `to` minus the position
  of `from` is `nominal`, and the real part may be anywhere from `nominal + lower` to
  `nominal + upper`.
- `references` (optional): `{id, from, to, nominal}`, dimensions shown for information only
  (in brackets on a drawing), with no tolerance.
- `requirements` (optional): `{id, from, to, min, max}`, a limit on the distance between two
  features: a fit, a clearance, a wall thickness.
- `unit`, `direction`, `source` (optional): only for messages and the record.

**What the checker tests**, exactly, with fractions:
- starting from the datum, each dimension places one new feature. A dimension between two
  features already placed is **redundant**, and refused (list it under `references` instead). A
  feature that no dimension reaches is **missing**, and refused;
- each reference dimension equals the value the dimensions give;
- for each requirement, the worst-case range (every dimension at the end of its tolerance that
  hurts most) lies inside `[min, max]`.

**What it proves**:
- the dimensions fix every feature (`placed`);
- they never fix one twice: any values at all can be built (`consistent`);
- each reference dimension adds up (`reference_closes`);
- for every part whose dimensions are all within their tolerances, each requirement holds
  (`requirement_holds`).
The worst-case range is also the true one: some part within all its tolerances reaches each end
(`DimChain.Chain.low_attained`, `high_attained`). So a refused requirement can really fail.

**Not checked**: that the data were read correctly from the drawing (the extraction step); that
the limits are the right ones; other directions, angles, form and position tolerances; and
statistical (root-sum-square) stack-up, which is a claim about probabilities, not a guarantee.
No drawing standard is checked: the rule "dimension each feature once" is common drawing
practice, and is stated here only as a mathematical property.

The Python producers are `dimension_chain_certificate` (from Python data),
`dimension_chain_from_csv` (one row per dimension) and `dimension_chain_from_dxf` (the linear
dimensions of a DXF drawing, through the optional package `ezdxf`). Example:
[`dimension_chain_shaft.py`](../examples/python/dimension_chain_shaft.py): a stepped shaft whose
bearing and gear must fit between a shoulder and a circlip groove, and a floor plan along one
wall. The refused versions have a redundant dimension, a missing one, a stack-up that breaks the
fit, and an overall length that does not add up.

# Flow-network-balance certificates

A `flow-network-balance` certificate lists the parts and lines of a P&ID (piping and
instrumentation diagram) or an HVAC duct diagram, with the design flows, as exported from the
drawing or model. The checker never sees the drawing. Schema:
[`schemas/flow-network-balance.schema.json`](../schemas/flow-network-balance.schema.json);
definitions: `Englib/Core/FlowBalance.lean`, `Englib/Cert/Core/FlowBalance.lean`.

- `nodes`: `{id, type}`. `type` is one of:
  - `source` or `sink`, with the `flow` it gives or takes;
  - `junction`;
  - `vessel`, with its `reliefLoad` from the relief study (optional);
  - `relief`: a safety valve or bursting disc, with its relieving `capacity`;
  - `disposal`: a flare or a vent.
- `lines`: `{id, from, to, flow}`, drawn in the direction of flow. Optional fields:
  - `capacity`;
  - `"isolation": true` for a line with a valve that can be closed. A valve locked or sealed
    open does not count.
- `unit`, `source` (optional): for the record only. Use one unit for every flow.

**What the checker tests**, exactly, with fractions:
- at every part, flow out minus flow in equals what the part gives: plus for a source, minus
  for a sink, zero for the rest;
- every flow is at least zero (it goes the drawn way), and at most its line's capacity;
- for every vessel, the lines with no isolation valve, followed in their drawn direction,
  lead to at least one relief device, and from it on to a disposal place. The capacities of all such devices add up to at
  least the vessel's relief load.

**What it proves**:
- balance at every part (`balance`), so the sources give exactly what the sinks take
  (`total`, from `Core.FlowNetwork`);
- flows within the lines (`within`);
- a relief path for every vessel (`relief_path`) and enough relief capacity (`relief_capacity`).

**Not checked**:
- that the diagram was read correctly (the extraction step);
- the flows themselves (they come from a process or air-flow calculation);
- the relief loads and capacities (they come from the relief study);
- anything but steady state: nothing builds up in a vessel;
- volume flows when the density changes (use mass flows then).

No standard (for example ISO 4126 or API 520/521) is quoted or checked.

The Python producers are `flow_network_certificate` and `flow_network_from_csv` (an equipment
list and a line list). Example: [`flow_network_plant.py`](../examples/python/flow_network_plant.py),
a separator with two safety valves, and an air-handling unit with four air terminals. The
refused versions:
- a separator that does not balance;
- block valves under the safety valves;
- the line to the flare drawn the wrong way;
- a single safety valve, too small for the relief load;
- a line drawn backwards;
- a feed line too small;
- a duct diagram that does not balance.

# Logic-schematic certificates

A `logic-schematic` certificate lists the gates and flip-flops of a logic schematic, and the
nets (wires) they read and drive. It is exported from the schematic editor as a netlist; the
checker never sees the drawing. Schema:
[`schemas/logic-schematic.schema.json`](../schemas/logic-schematic.schema.json); definitions:
`Englib/Electronics/Netlist.lean`, `Englib/Cert/Electronics/Netlist.lean`.

- `inputs`, `outputs`: the input and output nets.
- `gates`: `{id, type, inputs, output}`. `type` is one of:
  - `and`, `or`, `nand`, `nor`, `xor` or `xnor`, with two inputs or more;
  - `not` or `buf`, with one input.
- `flipFlops` (optional): `{id, d, q}`, D flip-flops. Their outputs `q` are the state.
- `maxFanout` (optional): the largest number of inputs one net may feed. Take it from the data
  sheet of the logic family.
- gate types also include `mux` (inputs `[a, b, select]`: `b` when `select` is 1) and the
  constants `zero` and `one` (no input).
- `table` (optional): rows `{inputs, state, outputs, next}`, written as strings of `0` and `1`.
  The bits follow the order of `inputs`, `flipFlops` and `outputs`.
- `timing` (optional): times from the data sheets, in one unit, counted from the clock edge:
  - `period`, `setup`;
  - `clockToQ` and `inputDelay`: when flip-flop outputs and inputs have settled, at the latest;
  - `gateDelays`: `{type, delay}`, the longest delay of each gate type (a gate may carry its own
    `delay`);
  - `outputRequired` (optional): when the outputs must have settled;
  - for the hold check (optional): `hold`, `clockToQMin`, `inputDelayMin` and `gateMinDelays`
    (the shortest delays; a gate may carry its own `minDelay`).

**What the checker tests**:
- every net has **exactly one driver** (an input, a flip-flop or a gate). Two drivers mean two
  outputs shorted together; no driver means a floating input;
- **no combinational loop**: the gates can be put in an order where each one reads only inputs,
  flip-flop outputs and gates placed before it. A loop with no flip-flop is refused, naming
  the gates in it. An SR latch made of two cross-coupled gates is such a loop;
- the fan-out of every net is at most `maxFanout`;
- each row of the table: the values on the nets are computed, checked gate by gate, and must
  give the row's outputs and next state. When the rows list every input and state, in counting
  order, the table is **complete**;
- with timing data, the latest time each net settles is computed gate by gate (the slowest
  input plus the gate's longest delay). Every flip-flop input must settle `setup` before the
  next clock edge, and every output by `outputRequired`. With hold data, the earliest time
  each net can change is computed the same way with the shortest delays; no flip-flop input
  may change before `hold`.

**What it proves**:
- the inputs and the state fix the value of every net (`determined`). So the circuit cannot
  oscillate or latch on its own;
- every net feeds at most the fan-out limit (`fanout_le`);
- for each row, any values that obey every gate give the row's outputs and next state
  (`table_holds`);
- with a complete table, the schematic does exactly what the table says, for every input and
  state (`complete_holds`);
- with timing data, for any real delays within the data sheet values, every flip-flop input
  has settled before the set-up time (`setup_met`), every output by its required time
  (`outputs_in_time`), and no flip-flop input changes within the hold time (`hold_met`).

**Not checked**:
- that the netlist matches the drawing (the extraction step);
- the delays themselves (they come from the data sheets);
- clock skew (the clock is taken to reach every flip-flop at the same time), glitches and
  metastability;
- voltage levels and loading currents;
- with an incomplete table, the rows it leaves out. The Python helper `logic_truth_table`
  lists every row by default.

The Python producers are:
- `logic_schematic_certificate`;
- `logic_truth_table`: makes the table from a Python function;
- `logic_schematic_from_yosys`: reads the JSON netlist that Yosys writes from Verilog (or from
  VHDL, through the GHDL plugin). It reads:
  - Yosys's gate cells (`$_AND_`, `$_MUX_`, `$_AOI3_`, …);
  - constant bits;
  - flip-flops on one clock, with or without a synchronous reset and an enable. These become a
    plain D flip-flop with a multiplexer in front.

  The clock is left out of the inputs. Refused, with the reason: asynchronous resets, latches,
  several clocks, and undefined bits.

Example from Verilog:
[`logic_schematic_counter4.py`](../examples/python/logic_schematic_counter4.py). It is a 4-bit
counter with reset and enable, made into gates by Yosys. All 256 rows of its state table are
checked against a spec written in Python.

Example: [`logic_schematic_adder.py`](../examples/python/logic_schematic_adder.py), a full adder
and a 2-bit counter with its timing. The refused versions:
- a wrong carry gate;
- two drivers on one net;
- a floating input;
- an SR latch;
- a fan-out limit that is broken;
- a clock too fast for the longest path;
- a hold time longer than the shortest path.

# Logic-equivalence certificates

A `logic-equivalence` certificate says that two netlists do the same thing: the same outputs
and the same next state, for every input and every state. It is for circuits too large for a
truth table (a 16-bit adder already has 8.6 billion rows). Schema:
[`schemas/logic-equivalence.schema.json`](../schemas/logic-equivalence.schema.json);
definitions: `Englib/Electronics/Equivalence.lean`, `Englib/Cert/Electronics/Equivalence.lean`.

- `left`, `right`: two netlists, each with the `inputs`, `outputs`, `gates` and `flipFlops`
  fields of a `logic-schematic` certificate. They must have the same inputs (same names, same
  order), the same number of outputs and the same number of flip-flops; outputs and flip-flops
  are matched in order.
- `proof`: an LRAT proof, as text, that the *miter* has no solution. The miter has one
  variable per net, clauses that say each gate does its job, and a clause that says some
  output or next-state bit differs. The checker builds it from the two netlists, so the
  proof must be for exactly that formula (`python/englib_cert/equivalence.py` builds the same
  one).
- `source` (optional): for the record.

The proof is checked by `Std.Tactic.BVDecide.LRAT.check`, which Lean's standard library proves
correct. The solver is not trusted. Only RUP steps are read (what CaDiCaL writes with
`--lrat`).

Inputs are matched by name. Outputs are matched by name when both netlists use the same
output names, else in their order. Flip-flops are matched by `id` when both use the same ids,
else in their order.

**After reset.** Add `depth` (a number `k`) and `stepProof`, and give each flip-flop its value
after reset (`"init": 0` or `1`). The claim is then: started from these reset values, the two
netlists give the same outputs at every clock step, for every sequence of inputs. The
flip-flops need not match, and their numbers may differ. The proof is by k-induction:
- `proof`: the outputs agree in the first `k` clock steps after reset;
- `stepProof`: from any states, `k` clock steps where the outputs agree are always followed
  by one where they agree.

The producer `logic_equivalence_certificate(left, right, depth="auto")` tries k = 1, 2, … .
If the two differ after reset, it raises `NotEquivalent` with an input sequence. If the step
does not close up to `max_depth` (states that are never reached can cause this, even when the
two do agree), it raises `StepFails`.

**Invariants.** Sometimes the step fails for every `k`, because of states that are never
reached. Example: a one-hot counter with no flip-flop on can stay "in agreement" with a binary
counter for as long as the enable input is 0, then differ. The fix is an *invariant*: facts that
are true in every state reached from reset, such as "flip-flop o0 is on only when both binary
bits are 0". Give it in `invariant`, as clauses:

```json
"invariant": [[{"side": "right", "net": "o0", "value": 0},
               {"side": "left", "net": "b0", "value": 0}]]
```

Each clause holds when at least one of its nets has its value. The checker then proves, with the
same two proofs, that at every clock step after reset the outputs agree **and** the invariant
holds (`Netlist.seq_equivalent`). A wrong invariant is refused, like a wrong proof.

The producer can look for one: `logic_equivalence_certificate(..., depth=1,
invariant={"width": 3})`. It simulates both netlists from reset, keeps the facts that held in
every state it saw (constant nets, nets equal or opposite to each other, clauses of up to
`width` flip-flop values), then uses the solver to drop the facts that a counterexample breaks
(the "Houdini" method), until both proofs go through. This search is a heuristic and is not
trusted: the checker proves what it finds. Invariants from other tools (for example IC3/PDR
model checkers) can be given the same way.

Size: every gate gives a number of clauses that grows in step with its number of inputs.
- AND, NAND, OR and NOR: `k + 1` clauses for `k` inputs.
- XOR and XNOR with 3 inputs or more: split into a chain of 2-input XORs, joined by `k - 2`
  helper variables (about `4 k` clauses). Lean proves that the helpers can always be given
  values (`Netlist.encGates_ok`), so the split changes nothing.
- MUX: 3 inputs, 8 clauses.

Speed: the proof is read by the LRAT parser that comes with Lean (compiled, text or binary
format). The gates are sorted in one pass. A pair of 512-bit adders (1025 inputs, a proof of
715 000 lines) is checked in about 20 seconds on a laptop.

Limits:
- without `depth`, flip-flops are matched one to one and every state is compared, reached or
  not;
- with `depth`, the step may not close for designs that agree only thanks to states never
  being reached. An invariant usually fixes this. The built-in search tries clauses of up to
  `width` flip-flop values; their number grows fast with the number of flip-flops, so for large
  designs an invariant from a dedicated tool (IC3/PDR) is the better source;
- reading the netlists from the designs stays under "evidence still needed", as do timing and
  electrical levels.

Example: [`logic_equivalence_adders.py`](../examples/python/logic_equivalence_adders.py), a
16-bit ripple-carry adder against a Kogge-Stone adder. The refused versions:
- a Kogge-Stone adder with one wrong wire: the solver finds an input where they differ, so no
  certificate is made;
- the right proof put next to the wrong adder: the checker refuses it.

Example after reset:
[`logic_equivalence_counters.py`](../examples/python/logic_equivalence_counters.py), a 4-bit
binary counter against a 4-bit Gray-code counter that shows the count in binary. Here k = 1.
The refused versions:
- the Gray counter with one flip-flop reset to 1: the solver finds an input where the two
  differ, so no certificate is made;
- the right proofs with a wrong reset value written in the certificate: the checker refuses it.

# Logic-arithmetic certificates

A `logic-arithmetic` certificate says that a netlist computes a formula over words of bits:
for example that the 16 outputs `p` of an 8 × 8 multiplier are the product of the inputs `a`
and `b`. No solver proof is needed: the checker proves the formula itself, by algebra
(`Netlist.Arith.arith_sound`).

```json
{ "kind": "logic-arithmetic",
  "netlist": {"inputs": ["a", "b"], "outputs": ["s", "c"],
              "gates": [{"id": "x", "type": "xor", "inputs": ["a", "b"], "output": "s"},
                        {"id": "y", "type": "and", "inputs": ["a", "b"], "output": "c"}]},
  "lhs": [{"words": [{"nets": ["s", "c"]}]}],
  "rhs": [{"words": [{"nets": ["a"]}]}, {"words": [{"nets": ["b"]}]}] }
```

- `lhs` and `rhs`: each a sum of terms. A term is an integer `coeff` (default 1) times a
  product of `words`. A word lists its nets, least significant bit first; with
  `"signed": true` it is read in two's complement.
- `modulusBits` (optional): the formula holds modulo `2^modulusBits`, for designs that keep
  only the low bits (an adder without its carry out). Left out: the formula holds exactly.
  The checker also works out the smallest and largest value of each side. If the two sides
  always differ by less than `2^modulusBits`, "equal modulo `2^modulusBits`" means "equal",
  and the report says the formula holds exactly (`Netlist.Arith.exact_of_dvd`). Example: an
  8 × 8 multiplier checked modulo `2^16` is exact, since `a · b` is at most `255²`.
- `steps` (optional): the order in which nets are replaced, with *rules*. They only make the
  check fast; they cannot make a wrong formula pass.

**When it fails**, the checker gives an input where the formula is false, the value of each
side and the wrong output bits, for example: `the formula is false when a = 1, b = 2: the
netlist gives p = 4, so the left side is 4 but the right side is 2`.

**How the check works.** Each gate is a small polynomial that is true on 0/1 values: AND is
`a·b`, XOR is `a + b − 2·a·b`, and so on. The checker starts from `left side − right side`
and replaces each gate's output by its polynomial, from the outputs back to the inputs. Each
replacement keeps the value. If the result is 0, the formula holds for every input. With a
modulus, every coefficient left must be a multiple of it.

**Rules, for speed.** Replacing gate by gate makes the polynomial grow very fast on
multipliers. A rule replaces a net by a different polynomial with the same value, for example
the sum of a full adder by `a + b + carry_in − 2·carry_out`. The checker tries every value of
the rule's `leaves` (8 values for a full adder) on the rule's `cone` of gates. A rule that
fails is refused. With one rule per adder, the carries cancel between neighbouring adders and
the polynomial stays at about `2·n²` terms for an `n`-bit multiplier. The Python producer
`logic_arithmetic_certificate(...)` finds the full and half adders by their truth tables
(`adder_steps`).

**Fast final adders.** Synthesis tools end a multiplier with a fast adder (carry look-ahead or
parallel prefix, such as Kogge-Stone). Its polynomials grow too fast for rules. A step can
instead hold an `adder` claim:

```json
{ "adder": { "a": ["x0", "x1"], "b": ["y0", "y1"], "s": ["p[2]", "p[3]"], "cout": "p[4]",
             "cone": ["…the gate outputs between a, b and s…"], "scale": 4,
             "proof": "…LRAT text…" } }
```

It says: the gates in `cone` add the words `a` and `b` (least significant bit first), giving
the sum `s` and the carry out `cout`: `s + 2^n · cout = a + b (+ cin)`. `cin` (a carry in)
and `cout` are optional. The checker copies the cone into a small netlist of its own (checking
each gate against the original), builds a ripple-carry adder of the same width, checks by
algebra that the ripple-carry adder adds, and checks the LRAT `proof` that the copy and the
ripple-carry adder give the same outputs for every input. It then subtracts `scale` times
`s + 2^n · cout − a − b − cin` from the polynomial in one step (`scale`, default 1, is the
weight of the first sum bit in the formula). Without `cout` the relation holds only modulo
`2^n`, so the formula's modulus must divide `scale · 2^n`. The Python producer finds the adder
and runs the SAT solver: `logic_arithmetic_certificate(..., steps="final-adder")`.

Speed, measured on array multipliers (AND gates and rows of adders), through the checker run
in Lean's interpreter: 16 × 16 bits (1,440 gates) in under 5 s; 32 × 32 bits (5,952 gates) in
8 s; 64 × 64 bits (24,192 gates) in 79 s. For comparison, a SAT proof that two 12 × 12
multipliers are equal took 84 s, and SAT does not reach 64 bits.

With adder claims: multipliers synthesised by Yosys (`synth -noabc`) of 8, 16 and 32 bits
(770, 1,534 and 6,277 gates) in 4, 4 and 10 s; a 32 × 32 multiplier with a carry-save array
and a Kogge-Stone final adder (6,264 gates) in 10 s. Without them, Yosys's 8-bit multiplier
did not finish in 5 minutes.

**Limits.**
- Designs that ABC has optimised gate by gate lose the shape of their adders: the producer
  does not find the final adder, and the check does not finish.
- Wide OR and XOR gates give `2^k` terms for `k` inputs.
- Reading the netlist from the design stays under "evidence still needed", as do timing and
  voltage levels.

Example: [`logic_arithmetic_multipliers.py`](../examples/python/logic_arithmetic_multipliers.py),
an 8 × 8 array multiplier (exact) and a 16-bit ripple-carry adder (modulo `2^16`). The refused
versions:
- the multiplier with two output bits swapped in the formula;
- the multiplier with a wrong rule (carry weight 1 instead of 2): its rule check fails.

# Model-references certificates

A `model-references` certificate lists the elements of a building model and the references
between them. It is exported from the model (an IFC file, a table); the checker never sees the
model. It goes with the `clash` kind, which checks positions. Schema:
[`schemas/model-references.schema.json`](../schemas/model-references.schema.json); definitions:
`Englib/Building/ModelReferences.lean`, `Englib/Cert/Building/ModelReferences.lean`.

- `elements`: `{id, type}`, with these optional fields:
  - `storey`: the storey the element is on (an element of type `storey`);
  - `host`: the element that hosts it, such as a door's wall;
  - `structural`: load-bearing;
  - `foundation`: a foundation, which must be structural;
  - `supportedBy`: the elements that carry it;
  - `box`: `{lo, hi}`, its bounding box (lowest and highest corners, `[x, y, z]`).
- `hostTypes` (optional): the types that can host. When left out, any type but `storey` can.

**What the checker tests**:
- every reference points to an element in the model. A storey reference points to a storey. A
  host has a type that can host, and is on the same storey as what it hosts;
- only structural elements carry others;
- starting from the foundations, each structural element is carried by one already reached.
  Structural elements never reached have **no load path**, and are refused by name;
- where both have boxes: each support's box touches the box of what it carries, and each
  host's box touches the box of what it hosts (the box test of the `clash` kind).

**What it proves**:
- the references hold (`storey_ok`, `host_ok`, `support_ok`);
- every structural element has a chain of supports down to a foundation (`grounded`);
- with boxes, every support and every host shares a point with what it carries
  (`support_touches`, `host_touches`).

A box only bounds the shape inside it. So when two boxes do not touch, the shapes cannot touch
either, and the refusal is certain. When the boxes touch, the shapes may still not.

**Not checked**:
- that the model was read correctly (the extraction step);
- that the load path is strong enough (that is the structural analysis);
- whether the shapes inside touching boxes really touch.

The Python producers are:
- `model_references_certificate`;
- `model_references_from_ifc`: reads storeys, containment, the walls that host doors and
  windows, `LoadBearing`, footings and piles. It needs the optional package `ifcopenshell`.
  IFC files seldom say which element carries which, so the supports are given separately.

Example: [`model_references_house.py`](../examples/python/model_references_house.py), a
two-storey frame, also written to IFC and read back when `ifcopenshell` is installed. The
refused versions:
- a storey that does not exist;
- a window on another storey than its wall;
- a beam resting on a partition;
- two beams resting only on each other;
- a column resting on nothing;
- a column said to rest on a beam, but drawn 0.1 m above it.

# Feature-control certificates

A `feature-control` certificate lists the GD&T feature control frames of a drawing and the
datums the drawing defines, as exported from the drawing or the CAD model. It also carries the
**rule set** to check them against. Schema:
[`schemas/feature-control.schema.json`](../schemas/feature-control.schema.json); definitions:
`Englib/Manufacturing/FeatureControl.lean`, `Englib/Cert/Manufacturing/FeatureControl.lean`.

- `rules`: the rule set. It has these fields:
  - `name`;
  - `sources`: where the rules come from;
  - `reviewed`: whether someone checked them against the standard;
  - `maxDatums` (optional): the most datums one frame may list;
  - `symbols`: `{symbol, datum, basis}`, where `datum` is `required`, `forbidden` or
    `optional`.
- `datums`: the datum letters the drawing defines.
- `frames`: `{id, feature, symbol, tolerance, datums}`, with the datums in order (primary
  first).

**What the checker tests**: every frame uses a symbol of the rule set, has a tolerance above
zero, and lists only datums the drawing defines, none twice, and no more than `maxDatums`. It
lists a datum exactly when the symbol's rule asks for one.

**What it proves**: every frame obeys the rule set given (`frame_ok`). It does **not** prove
that the rule set matches any standard. The report repeats the rule set's sources and says
whether it was reviewed.

**Not checked**: that the frames were read correctly (the extraction step); the tolerance
values; modifiers such as maximum material condition; how the datums are built.

The Python producer is `feature_control_certificate`. Its default rule set,
`GDT_DATUM_RULES`, says which symbols take a datum. It comes from a manufacturer's tutorial and
marks each rule as stated by the source or inferred from it. It is **not checked against ISO
1101** (see `references/HELP_NEEDED.md`). Example:
[`feature_control_bracket.py`](../examples/python/feature_control_bracket.py), a bracket. The
refused versions:
- flatness with a datum;
- a position with no datum;
- a datum the drawing does not define;
- a datum listed twice;
- a symbol name the rule set does not use;
- a zero tolerance.

# Schedule certificates

A `schedule` certificate gives
`duration`, `before` (pairs of tasks, numbered from 0), `start`, `finish` and a `critical` chain.
Schema: [`schemas/schedule.schema.json`](../schemas/schedule.schema.json); definitions: `Englib/Manufacturing/Schedule.lean`,
`Englib/Cert/Manufacturing/Schedule.lean`.

**What it proves**: a plan is possible and no plan is shorter.

# Floating certificates

A `floating` certificate gives
`length`, `breadth`, `deck`, `mass`, `centre`, `water`, `tilt`, `margin`.
Schema: [`schemas/floating.schema.json`](../schemas/floating.schema.json); definitions: `Englib/Maritime/Floating.lean`,
`Englib/Cert/Maritime/Floating.lean`.

**What it proves**: a box-shaped barge comes back after a tilt.

# Cable certificates

A certificate of kind `cable` gives
`span`, `load`, `pull`, `strength`, `sag`.
Schema: [`schemas/cable.schema.json`](../schemas/cable.schema.json); definitions:
`Englib/Civil/Cable/Cable.lean`, `Englib/Cert/Civil/Cable/Cable.lean`.

**What it proves**: a cable carries a uniform load and does not sag too much.

# Storeys certificates

A certificate of kind `storeys` gives
`force`, `stiffness`, `strength`, `drift` (lists, lowest floor first).
Schema: [`schemas/storeys.schema.json`](../schemas/storeys.schema.json); definitions:
`Englib/Civil/Seismic/Storeys.lean`, `Englib/Cert/Civil/Seismic/Storeys.lean`.

**What it proves**: a building pushed sideways by given forces is strong and stiff enough (no standard is checked).

# Logic-property certificates

A `logic-property` certificate says that some signals of a circuit with flip-flops are 1 at
every clock step after reset, for every input sequence. These are the *assertions* of a
hardware design: a value stays in its range, a rule holds, two outputs are never on together.
It can also show *covers*: events that can happen.

```json
{ "kind": "logic-property",
  "netlist": {"inputs": ["occlusion"], "outputs": ["count[0]", "…"], "gates": ["…"],
              "flipFlops": [{"id": "r0", "d": "n5", "q": "count[0]", "init": 0}, "…"]},
  "properties": ["at_most_9"],
  "depth": 1, "proof": "…LRAT…", "stepProof": "…LRAT…",
  "covers": [{"net": "at_9", "steps": ["1", "1", "1", "1", "1", "1", "1", "1", "1", "1"]}] }
```

- `netlist`: as in `logic-schematic`; every flip-flop needs `init`, its value after reset.
- `properties`: the nets that must always be 1. `depth`, `proof`, `stepProof`: the proof by
  k-induction. The base proof shows that the properties hold in the first `depth` clock steps
  after reset; the step proof shows that if they hold for `depth` steps in a row, they hold at
  the next one. Both are LRAT proofs from a SAT solver, checked by Lean's verified checker.
- `invariant` (optional): clauses of `{"net", "value"}` that are true in every state reached
  after reset. They help the step when unreached states would break it. They are proved too.
- `covers` (optional): for each, a net and the inputs at each clock step after reset (strings
  of `0` and `1`, in the order of `inputs`). The checker runs the circuit on those inputs and
  checks that the net is 1 at the last step.

**How it is proved.** A property net is always 1 when the circuit, with the property nets as
its outputs, behaves like a circuit whose outputs are always 1. That is the equivalence after
reset of `logic-equivalence` (`Netlist.prop_holds`).

**When it fails**, the checker gives the shortest input sequence it finds that breaks a
property, for example: `property at_most_9 is false: it is 0 at clock step 11 after reset.
Inputs used: steps 1 to 10: occlusion = 1; step 11: occlusion = 0`.

The Python producer is `logic_property_certificate(netlist, properties, covers=...)`; it finds
the proofs and the cover inputs with a SAT solver. Example:
`examples/python/logic_property_alarm_counter.py`.

**Limits.** One clock, and a reset state for every flip-flop. Timing and voltages are not
checked. When k-induction does not close, an invariant is needed.

# Logic certificates

A certificate of kind `logic` gives
`inputs` (how many), and two circuits `left` and `right`, each with `gates` (the two wires each NAND
gate reads) and `outputs` (wires). Wires are numbered: first the inputs, then one per gate.
Schema: [`schemas/logic.schema.json`](../schemas/logic.schema.json); definitions:
`Englib/Electronics/Logic.lean`, `Englib/Cert/Electronics/Logic.lean`.

**What it proves**: two circuits of NAND gates give the same outputs.

# Amplifier certificates

A certificate of kind `amplifier` gives
`alone`, `rLow`, `rHigh`, `sLow`, `sHigh`, `low`, `high`.
Schema: [`schemas/amplifier.schema.json`](../schemas/amplifier.schema.json); definitions:
`Englib/Electronics/Amplifier.lean`, `Englib/Cert/Electronics/Amplifier.lean`.

**What it proves**: the gain of an amplifier with feedback stays within limits.

# Queue certificates

A certificate of kind `queue` gives
`arrive`, `serve`, `places`, `lost`.
Schema: [`schemas/queue.schema.json`](../schemas/queue.schema.json); definitions:
`Englib/Manufacturing/Queue.lean`, `Englib/Cert/Manufacturing/Queue.lean`.

**What it proves**: a waiting line with few places loses few customers.

# Sampling certificates

A certificate of kind `sampling` gives
`size`, `allowed`, `good`, `refuse`, `bad`, `miss`.
Schema: [`schemas/sampling.schema.json`](../schemas/sampling.schema.json); definitions:
`Englib/Manufacturing/Quality.lean`, `Englib/Cert/Manufacturing/Quality.lean`.

**What it proves**: both risks of a sampling plan are small.

# Dosing certificates

A certificate of kind `dosing` gives
`dose`, `keepLow`, `keepHigh`, `after`, `low`, `high`.
Schema: [`schemas/dosing.schema.json`](../schemas/dosing.schema.json); definitions:
`Englib/Biomedical/Dosing.lean`, `Englib/Cert/Biomedical/Dosing.lean`.

**What it proves**: repeated doses stay between two concentrations (not medical advice).

# AC grid certificates

A certificate of kind `ac-grid` gives
`buses`, `lines`, `tolerance`, `low`, `high`.
A bus has `re`, `im`, `active`, `reactive`, `free`; a line `u`, `v`, `r`, `x`, `limit`.
Schema: [`schemas/ac-grid.schema.json`](../schemas/ac-grid.schema.json); definitions:
`Englib/Electrical/Power/ACGrid.lean`, `Englib/Cert/Electrical/Power/ACGrid.lean`.

**What it proves**: a grid in alternating current gives the powers asked, within its limits.

# Spring certificates

A certificate of kind `spring` gives
`force`, `coil`, `wire`, `turns`, `modulus`, `correction`, `allowed`, `room`.
Schema: [`schemas/spring.schema.json`](../schemas/spring.schema.json); definitions:
`Englib/Mechanical/Machine/Spring.lean`, `Englib/Cert/Mechanical/Machine/Spring.lean`.

**What it proves**: the stress of a coil spring is allowed and its coils do not touch.

# Joint group certificates

A certificate of kind `joint-group` gives
`pieces`, `fx`, `fy`, `moment`, `allowed`. A piece has `area`, `x` and `y`, from the centre.
Schema: [`schemas/joint-group.schema.json`](../schemas/joint-group.schema.json); definitions:
`Englib/Mechanical/Machine/Group.lean`, `Englib/Cert/Mechanical/Machine/Group.lean`.

**What it proves**: a group of bolts or welds carries its load (no standard is checked).

# PID certificates

A certificate of kind `pid` gives
`massLow`, `massHigh`, `damping`, `stiffness`, `kp`, `ki`, `kd`.
Schema: [`schemas/pid.schema.json`](../schemas/pid.schema.json); definitions:
`Englib/Control/PID.lean`, `Englib/Cert/Control/PID.lean`.

**What it proves**: a controller with three actions keeps a mass stable.

# Chemical equilibrium certificates

A certificate of kind `chemical-equilibrium` gives
`start`, `reactant`, `product`, `constant`, `lo`, `hi`.
Schema: [`schemas/chemical-equilibrium.schema.json`](../schemas/chemical-equilibrium.schema.json); definitions:
`Englib/Chemical/Equilibrium.lean`, `Englib/Cert/Chemical/Equilibrium.lean`.

**What it proves**: a chemical reaction stops inside a bracket.

# Column certificates

A certificate of kind `column` gives
`volatility`, `reflux`, `feed`, `top`, `share`, `above`, `stages`.
Schema: [`schemas/column.schema.json`](../schemas/column.schema.json); definitions:
`Englib/Chemical/Distillation.lean`, `Englib/Cert/Chemical/Distillation.lean`.

**What it proves**: a distillation column has enough ideal stages.

# Braking certificates

A certificate of kind `braking` gives
`speed`, `reaction`, `slowing`, `distance`.
Schema: [`schemas/braking.schema.json`](../schemas/braking.schema.json); definitions:
`Englib/Automotive/Braking.lean`, `Englib/Cert/Automotive/Braking.lean`.

**What it proves**: a car stops within a free distance.

# Route certificates

A certificate of kind `route` gives
`links` (`a`, `b`, `length`; one way), `route` (places in order) and `prices` (one per place).
Places are numbered from 0. On the route, each length is the difference of two prices.
Schema: [`schemas/route.schema.json`](../schemas/route.schema.json); definitions:
`Englib/Communications/Routing.lean`, `Englib/Cert/Communications/Routing.lean`.

**What it proves**: no route between two places is shorter.

# Risk certificates

A certificate of kind `risk` gives
`parts` (largest chance of failure of each), `causes` (sets of parts, numbered from 0) and `limit`.
Schema: [`schemas/risk.schema.json`](../schemas/risk.schema.json); definitions:
`Englib/Practice/Risk.lean`, `Englib/Cert/Practice/Risk.lean`.

**What it proves**: the chance of an accident is below a limit.

# Logic-level certificates

A digital output sends a low (at most `vol` volts) or a high (at least `voh`, at most `top`). The
input it drives reads anything up to `vil` as low and anything from `vih` as high. A voltage above
its `vmax` can damage it. The room left (the *noise margin*) protects against noise.

A `logic-levels` certificate lists `links`: `name`, `driver` (`vol`, `voh`, `top`, from its
datasheet) and `receiver` (`vmax`, and either `family`, `TTL` or `CMOS` with its `supply`, or
`vil` and `vih` from its datasheet). Optional `margin`: the room wanted on both sides, in V.

**What it proves** (`VerifiedLogicLevels.reads`): every high the output sends is read as high,
every low as low, each with the margin, and no output damages its input.

**Usual thresholds.** TTL inputs: 0.8 V and 2 V. CMOS inputs: 30% and 70% of their supply. From
the Wikipedia page "Logic level". A real part's datasheet may differ: give `vil` and `vih` then.

**Report.**
- `sensor alert: a high may be only 2.9 V, but the input needs 3.7 V to read it as high (with
  the 0.2 V margin). Fix: use a level shifter, or an input with TTL levels (such as 74HCT),
  which reads 2 V as high`.
- `display data: the output can reach 5 V, more than the 3.6 V the input takes. Fix: use a level
  shifter, or an input that takes 5 V`.
- A pass names the link with the least room against noise.

Schema: [`schemas/logic-levels.schema.json`](../schemas/logic-levels.schema.json); definitions:
`Englib/Electronics/LogicLevels.lean`, `Englib/Cert/Electronics/LogicLevels.lean`.

# Tool-room certificates

A socket or key must fit over each bolt. Seen from above, the tool takes a circle around the
bolt. It also needs free height above the bolt.

A `tool-room` certificate gives `unit` and:
- `tools`: `name`, `radius` (the circle around the bolt, half the socket's outside diameter),
  `length`;
- `fasteners`: `name`, `x`, `y`, `tool`, `headroom` (the free height above the bolt);
- `obstacles`: circles `name`, `x`, `y`, `radius`, standing in the tool's height range.

**What it proves** (`VerifiedToolRoom.room`): every bolt has the free height its tool needs, and
no obstacle overlaps the tool's circle.

**Large designs.** The obstacles are sorted from left to right. Each bolt is compared only with
the obstacles within its tool's reach. The proof shows the others cannot be too close.

**Report.**
- A fail names each bolt, what is in the way and by how much: `flange bolt 1: bracket is in the
  way of socket 16 (about 2 mm too close)`. A short headroom is named too.
- A pass gives the bolt with the least room.

Englib has no catalog of socket sizes yet: they come from the maker, in `tools`.

Schema: [`schemas/tool-room.schema.json`](../schemas/tool-room.schema.json); definitions:
`Englib/Practice/ToolRoom.lean`, `Englib/Cert/Practice/ToolRoom.lean`.

# Spanner-swing certificates

An open-end spanner turns a nut by swinging through an angle, often 60°. Seen from above, its
handle sweeps a slice of a disc around the bolt. Nothing may stand in that slice.

A `spanner-swing` certificate gives `unit` and:
- `spanners`: `name`, `length` (from the bolt's centre to the far end), `width` (the widest
  part, usually the head);
- `fasteners`: `name`, `x`, `y`, `spanner`, `start` and `finish`: where the handle points at the
  start and at the end of the swing, as `{"x", "y"}` (only the direction counts). The swing is
  the shorter turn between them, less than half a turn;
- `obstacles`: circles `name`, `x`, `y`, `radius`, at the height of the spanner.

**What it proves** (`VerifiedSpannerSwing.room`): along the whole swing, the spanner stays clear
of every obstacle. The spanner is taken as a bar as wide as its widest part, all along.

**How.** Each obstacle is either out of reach, or a straight line is found that keeps it apart
from the slice. The checker finds the line; Lean checks it with exact fractions, no square
roots. Obstacles are sorted along `x` or `y` (whichever spreads them out more), so each bolt is
compared only with the obstacles within reach.

**Report.**
- A fail names each bolt, what is in the way and by how much: `motor foot bolt 1: cable tray
  post is in the way of open-end spanner 13 as it turns (about 32 mm too close)`.
- A pass gives the bolt with the least room.

Spanner sizes come from the maker, in `spanners`. Directions in degrees can be turned into
`start` and `finish` with the Python producer.

Schema: [`schemas/spanner-swing.schema.json`](../schemas/spanner-swing.schema.json);
definitions: `Englib/Practice/SpannerSwing.lean`, `Englib/Cert/Practice/SpannerSwing.lean`.

## Controllability certificates

A system moves in whole steps: `x(k+1) = A x(k) + B u(k)`, and the sensors read
`y(k) = C x(k)`. Here `x` holds the `n` states, `u` the inputs, `y` the sensor readings.

A `controllability` certificate gives `A` (`n × n`) and at least one of:
- `B` (`n × m`, one column per input): asks whether the inputs can steer every state;
- `C` (`p × n`, one row per sensor): asks whether the sensors can see every state.

`states` (optional) names the states for the messages.

**What it proves.**
- **Controllable** (`VerifiedControllability.reach`): starting from rest, the inputs can bring
  the system to any state in `n` steps.
- **Observable** (`VerifiedControllability.recover`): a fixed formula turns the first `n` sensor
  readings into the starting state (with the inputs at zero).
- **Not controllable**: the checker names a combination of states that the inputs can never
  change (`StateSpace.stuck`): `the inputs can never change the combination level of tank 1 −
  level of tank 2`.
- **Not observable**: the checker names a change of the starting state that the sensors can never
  see (`StateSpace.same_outputs`): `the sensors cannot tell apart two starting states that differ
  only in position`.

The "never" parts hold for all time, not only for `n` steps. The proof uses the Cayley–Hamilton
theorem.

**How.** These are the usual (Kalman) rank tests on `[B, AB, …, Aⁿ⁻¹B]` and on
`[C; CA; …; CAⁿ⁻¹]`. The checker finds the answer itself, and Lean checks it:
- To show full rank, it works with whole numbers modulo the prime `2³¹ − 1`. If the matrix has
  full rank modulo that prime, it has full rank over the fractions too: its determinant is not a
  multiple of the prime, so it is not 0 (`StateSpace.inputFormula_of_mod`). The numbers stay
  small, where exact fractions in `Aᵏ B` grow to thousands of digits.
- To refuse, it uses exact fractions and finds the combination that cannot move.

Sensors are handled as inputs of the transposed system (`Aᵀ`, `Cᵀ`).

**Limits.** The proofs are for steps (discrete time). For `ẋ = A x + B u` (continuous time), the
same matrices give the usual rank test, but Englib does not prove its meaning in continuous
time. Large dense systems take longer: about 12 s for 80 states and 76 s for 160 (one input,
one sensor).

Schema: [`schemas/controllability.schema.json`](../schemas/controllability.schema.json);
definitions: `Englib/Core/Dynamics/Controllability.lean`,
`Englib/Cert/Core/Dynamics/Controllability.lean`.

# Assembly certificates

Some parts are in the way of others: a cover is in the way of the pump under it. So the pump goes
in before the cover, and the cover comes off before the pump.

An `assembly` certificate gives `parts` (names) and `inTheWay` (pairs: `blocker` is in the way
of `part`). Optional: `order`, the order you plan; `reach`, parts to reach for maintenance.

**What it proves.**
- `VerifiedAssembly.before`: every part goes in before the parts in its way. Englib finds such
  an order, or checks yours.
- `VerifiedAssembly.removal_exact`: for each part to reach, the list of parts to take off is
  exactly what must come off. Nothing is missing, and nothing extra is listed.

**Report.**
- `to reach pump, take off coupling guard, cover, pipe flange, coupling, in that order`.
- A loop makes any order impossible, and the loop is named: `these parts are in each other's
  way, in a loop: C → B → A → C (each is in the way of the next)`.
- A planned order that is wrong names the first problem and gives an order that works.

Not checked: room to move each part in and out, tools, lifting.

Schema: [`schemas/assembly.schema.json`](../schemas/assembly.schema.json); definitions:
`Englib/Practice/Assembly.lean`, `Englib/Cert/Practice/Assembly.lean`.

# Toolkit certificates

Each bolt or screw needs one tool size: a spanner as wide as a hex head (16 mm for an M10), or a
hex key for socket-head, button-head and grub screws. A design is easier to build and repair when
a small kit turns all its fasteners.

A `tools` certificate lists `fasteners` (`name`, `thread` such as `M10`, `head`: `hex`,
`hex-din`, `socket`, `button` or `grub`) and, optionally, the `kit` (tools written like
`spanner 16` or `hex key 8`) and `maxTools`, the most different tools allowed.

**What it proves**: every fastener's tool is in the kit (`VerifiedTools.in_kit`), and the design
needs at most `maxTools` different tools (`VerifiedTools.few_tools`). Not checked: room to
reach each fastener with its tool.

**Report.**
- Missing tools are named, with the fasteners that need them. For a hex head, it also says when
  the other hex size (ISO or older DIN) is already in the kit: `Missing: spanner 17 (for motor
  mount: or use the ISO hex size, spanner 16, already in the kit)`.
- Too many tools: the least used tools are named, since changing their fasteners saves a tool.
- A pass lists each tool and how many fasteners use it, and kit tools never used.

**Catalog.** Tool sizes for M1 to M64: the "Spanner (wrench) sizes" table of Wikipedia's "ISO
metric screw thread" page. One cell is left out (socket-head key for M14, which reads the same as
M12). Secondary source, still to be checked against the standards.

Schema: [`schemas/tools.schema.json`](../schemas/tools.schema.json); definitions:
`Englib/Mechanical/Machine/Tools.lean`, `Englib/Cert/Mechanical/Machine/Tools.lean`.

# Availability certificates

A part works for a while, fails, and is repaired. On average it works `MTBF` (mean time between
failures) and is down `MTTR` (mean time to repair). So it works `MTBF / (MTBF + MTTR)` of the
time. A system is a chain of parts that must all work. A part may have spare copies running
beside it: then it works while one copy works.

An `availability` certificate gives `timeUnit`, `target` (such as `999/1000`) and `parts`
(`name`, `mtbf`, `mttr`, optional `copies`, default 1).

**What it proves** (`VerifiedAvailability.enough`): the system works at least the target share
of the time. The model: long-run averages, independent failures, and switching to a copy always
works. Also proved: one more copy never makes a part less available (`Availability.group_mono`).

**Report.**
- A fail names the weakest part and two fixes: more copies, or a shorter repair time.
  Example: `not available enough: the system works 98.79% of the time, less than the 99.9%
  asked for; it is down 1.21% of the time, about 106 hours a year. The weakest part is pump
  (works 98.81% of the time). Fix: raise the copies of pump to 2 (now 1); or cut the repair
  time of pump to 1.68 hours (now 24)`.
- A pass gives the downtime and names copies you could drop.

With times in hours, the downtime is also given in hours a year (365.25 days).

Schema: [`schemas/availability.schema.json`](../schemas/availability.schema.json); definitions:
`Englib/Practice/Availability.lean`, `Englib/Cert/Practice/Availability.lean`.

# Spares certificates

Parts fail now and then, and each failed part is replaced from a stock of spares. Do the spares
last the period?

A `spares` certificate gives `timeUnit`, `period`, `target` (the chance asked for, such as
`9/10`) and `parts`. Each part has `name`, `inService` (how many the system uses), `rate`
(failures per part per time unit, 1 / MTBF) and `stock` (spares at the start).

**What it proves** (`VerifiedSpares.enough`): the chance that every stock lasts is at least the
target. The model: failures are random, at a steady rate, and independent, and there is no
refill during the period. With `m` failures expected, `s` spares last with chance
`e^(−m) · (1 + m + m²/2! + … + mˢ/s!)`. The checker uses a fraction below `e^(−m)`, so its chance
is never too high.

**Report.**
- A fail names the weakest part and the smallest stocks that pass: `not enough spares: the
  chance that every stock lasts 2 years is only 52%, less than the 90% asked for. The weakest
  part is pump seal (1.6 failures expected, 1 in stock). Fix: raise the stock of pump seal to 3
  (now 1)`.
- A pass names the parts where you could keep one spare fewer and still pass.

Schema: [`schemas/spares.schema.json`](../schemas/spares.schema.json); definitions:
`Englib/Practice/Spares.lean`, `Englib/Cert/Practice/Spares.lean`.

# Fit certificates

A shaft goes into a hole. Neither is made exactly to size: each may be off by a small amount,
within limits named by a code. `H7` is a hole and `g6` a shaft; the pair `H7/g6` is a *fit*.
The *gap* is hole size minus shaft size. A negative gap is an *overlap*: the shaft must be
pressed in.

A `fit` certificate gives `diameter` (mm, above 0, up to 120), `fit` (`"H7/g6"`) and,
optionally, what the design needs: `minClearance` and `maxClearance` in µm (negative values
are overlaps). Englib reads the limits from its catalog (`Fits.tolerances`).

**What it proves** (`VerifiedFit.within`): any hole and shaft made within their limits have a gap
between the two values asked for.

**Report.**
- A fail says which way and proposes a common fit that passes: `H7/k6 at 40 mm is too tight:
  the parts can overlap by 18 µm, but the design needs a gap of at least 5 µm. Fix: use H7/g6
  (gap 9 to 50 µm, so the parts always slide)`.
- A pass names a common fit that also passes and is easier to make, if there is one: `H8/f7
  also passes and is easier to make (parts may vary by 64 µm in all, instead of 41)`.

**Catalog.** Common tolerances (c11, d9, f7, g6, h6, h7, h9, h11, k6, n6, p6, s6, u6 and C11,
D9, F8, G7, H7, H8, H9, H11, K7, N7, P7, S7, U7) from 0 to 120 mm, from the table on
Wikipedia's "Engineering fit" page. Every cell was checked: tolerances of the same grade have the
same width in each size band. One cell (c11, 6–10 mm) failed that check and is corrected in the
source file, which explains how. Common fits: the ISO 286-1 hole-basis list (H11/c11 to H7/u6).
Both are secondary sources, still to be checked against ISO 286-2.

Schema: [`schemas/fit.schema.json`](../schemas/fit.schema.json); definitions:
`Englib/Mechanical/Machine/Fits.lean`, `Englib/Cert/Mechanical/Machine/Fits.lean`.

# Radioactive-decay certificates

A radioactive substance halves every *half-life*. Waste, a used part or a plant being taken
apart holds several substances. It may be handled or released once their total is below a limit.

A `radioactive-decay` certificate gives `unit` (of the amounts, e.g. `Bq`), `timeUnit`, `wait`,
`limit` and `substances` (`name`, `amount` at the start, `halfLife`).

**What it proves**: after `wait`, the total `Σ A₀ · 2^(−wait/T)` is at most `limit`.

**On the safe side.** The checker counts only whole half-lives. It may count up to twice what is
really left, so a borderline design can be refused. The wait it proposes can be up to one
half-life longer than needed.

**Report.** The amount left, the substance that makes most of it and, on a fail, the shortest
wait that passes: `most of it is Co-60 (67.6%). Fix: wait at least 60.2 years`.

Not covered: substances made by the decay of others (decay chains).

**Decay heat.** The same kind checks that a reactor's decay heat has fallen below what its
cooling removes. Give each group's heat at shutdown as its `amount` (for example in kW), its
half-life, and the cooling capacity as `limit`. Englib has no built-in decay-heat groups: take
them from a named standard. The example `valid_decay_heat_cooling.json` uses made-up numbers.

**Pollutants.** The same kind also checks a pollutant that breaks down at a steady rate: give
its half-life, the amount at the start and the limit.

Schema: [`schemas/radioactive-decay.schema.json`](../schemas/radioactive-decay.schema.json);
definitions: `Englib/Resources/Nuclear/Decay.lean`, `Englib/Cert/Resources/Nuclear/Decay.lean`.

# End-of-life certificates

At the end of its life, each part of a product goes one way: reused, recycled, burnt for
energy, or thrown away. A target asks that some share of the mass goes the ways that count.
This check is done on the design, part by part. (`recycling` checks waste streams instead.)

An `end-of-life` certificate gives the mass `unit`, the `target` (a share between 0 and 1), the
routes that `counts` (`reuse`, `recycle`, `energy`, `landfill`), and the `parts`. Each part has
a `name`, a `mass` and a `route`.

**What it proves** (`VerifiedEndOfLife.target_le`): the share of the mass going the ways that
count is at least the target.

**What it does not prove**: that each part really goes that way. That needs a recycler who takes
it. Which routes count, and the target, come from whoever sets the target (a law or a customer).

**Report.**
- A refusal says how far short the design is. It names the fewest parts, heaviest first, that
  would close the gap: `only 79.1% of the mass is reused or recycled, less than the 85% target:
  11.45 kg short. Fix: send these parts a way that counts, or redesign them so they can be:
  "motor" (25 kg, now thrown away)`.
- A pass gives the share and names the heaviest part that does not count.

Schema: [`schemas/end-of-life.schema.json`](../schemas/end-of-life.schema.json); definitions:
`Englib/Practice/EndOfLife.lean`, `Englib/Cert/Practice/EndOfLife.lean`.

# Lift certificates

A crane's load chart, from its maker, gives the largest load it may lift at each radius. The
radius is the distance from the crane's centre to the hook. Between two listed radii, the usual
rule is to read the next larger listed radius, which gives the smaller capacity.

A `lifts` certificate gives `radiusUnit`, `loadUnit`, `cranes` (each with a `name` and a
`chart` of `radius` and `capacity` rows, by increasing radius) and `lifts` (each with a `name`,
its `crane`, the `radius` and the `load`). The load includes the hook block and the rigging.
`share` (optional, default 1) allows only part of the chart, such as 3/4 for a critical lift.

**What it proves** (`VerifiedLifts.within_chart`): every lift is within its crane's chart, read
at the next larger listed radius, times the share.

**What it does not prove**: that the chart fits the crane's set-up (counterweight, outriggers,
boom length), or that the ground holds the crane. Englib has no built-in cranes.

**Report.**
- A refusal names the lift, the numbers and two fixes: `"pump skid": 15 t at 9 m is more than
  the 13 t "crane A" may lift there, read at 10 m. Fix: bring it within 8 m of the crane, or use
  "crane B", which can`.
- A radius beyond the chart is refused too.
- A pass names the lift closest to its limit.

Schema: [`schemas/lifts.schema.json`](../schemas/lifts.schema.json); definitions:
`Englib/Civil/Construction/Lifts.lean`, `Englib/Cert/Civil/Construction/Lifts.lean`.

# Machine certificates

Can this machine make this part? A press brake bends sheets up to some length and thickness. A
lathe turns parts up to some diameter and holds some tolerance grade. This check is done while
designing, before anything is ordered.

A `machines` certificate lists `machines`, each with its `limits`: a `property` (`length`,
`thickness`, `inside bend radius`), a `unit`, and a `min`, a `max` or both. It lists `parts`,
each with the `machine` that makes it and its `needs`: a `property` and a `value`, in the unit
of that machine's limit. A tolerance grade is a number where lower is finer (IT6 is finer than
IT9), so a machine's finest grade is its `min`.

**What it proves** (`VerifiedMachines.within`): every value each part needs is within its
machine's limits.

**What it does not prove**: that the limits are right. They come from the machine's maker or
from the shop. Englib has no built-in machines.

**Report.** A refusal names the part, the machine and the value out of range. It suggests other
listed machines that can make the part: `"bracket" cannot be made on "press brake PB-100":
length 3500 mm is above its largest, 3000 mm. Fix: make it on "press brake PB-200", which can,
or change the design`. If the machine has no limit for a property the part needs, it says so.

Schema: [`schemas/machines.schema.json`](../schemas/machines.schema.json); definitions:
`Englib/Manufacturing/Capability.lean`, `Englib/Cert/Manufacturing/Capability.lean`.

# Mix-up certificates

Two plugs that look the same can be swapped by mistake. So can two parts with the same shape.
A part whose direction matters can go in the wrong way round. This check catches both, at
design time.

A `mix-ups` certificate lists `parts`. List each different part once; identical parts are one
entry. Each part has:
- `name`;
- `fit`: what decides where it fits. For a plug: its family, pin count and coding (`DT 2-pin,
  key A`). For a part: its shape or seat;
- `way`: `any` (works either way round), `keyed` (fits one way only), or `unkeyed` (its
  direction matters, but nothing stops the wrong way).

`zones` (optional) groups the parts a fitter can reach from the same spot, such as an engine bay
or a cabinet. Parts in different zones may share a fit. Without zones, all parts are in one
zone.

**What it proves.**
- In each zone, two parts with the same fit are the same part, so no part fits another's place
  (`VerifiedMixUps.no_swap`).
- Every part works either way round or fits one way only (`VerifiedMixUps.right_way`).

**What it does not prove**: that a fit key really keeps other parts out. The fit keys come from
the designer.

**Report.** A refusal names each problem and its fix: `in "engine bay", "oil sensor plug" and
"water sensor plug" have the same fit (DT 2-pin, key A): one can go in the other's place. Fix:
give one of them a different coding, pin count or shape`.

Schema: [`schemas/mix-ups.schema.json`](../schemas/mix-ups.schema.json); definitions:
`Englib/Practice/MixUps.lean`, `Englib/Cert/Practice/MixUps.lean`.

# Trade-off certificates

Several options are scored on the same criteria: cost, mass, flow. One option *beats* another
when it is as good or better on every criterion, and strictly better on at least one. Nobody
should choose an option that another one beats, unless the list is missing a criterion.

A `trade-off` certificate gives `criteria` (each with a `name`, an optional `unit`, and
`better`: `lower` or `higher`), `options` (each with a `name` and one value per criterion, in
the same order), and the `chosen` option's name.

**What it proves** (`VerifiedTradeOff.not_beaten`): no option beats the chosen one.

**What it does not prove**: that the chosen option is the right one. Picking among options that
are not beaten depends on what matters most, and that is a human decision.

**Report.**
- A refusal names an option that beats the chosen one, with the numbers side by side: `"pump
  B" is beaten by "pump D": "pump D" is as good or better on every point (cost 1400 vs 1500 EUR,
  flow 55 vs 55 m3/h, power 6 vs 6 kW) and better on cost. Fix: choose "pump D", or add the
  criterion that makes "pump B" the better choice`.
- A pass names the criteria where the chosen option is the best of all, or says it is a
  compromise.

Schema: [`schemas/trade-off.schema.json`](../schemas/trade-off.schema.json); definitions:
`Englib/Practice/TradeOff.lean`, `Englib/Cert/Practice/TradeOff.lean`.

# Single-point certificates

A network of parts joined by links: cables, pipes, switches, pumps. A *single point of failure*
is a part that, if it fails alone, cuts the `target` off from the `source`.

A `single-points` certificate gives `parts` (names), `links` (pairs of names; they work both
ways), `source` and `target`. To check a cable or pipe too, list it as a part between its two
ends. `redundant` (optional): refuse if there is any single point of failure.

**What it proves.** The list of single points is exact:
- every route from the source to the target passes through each part named
  (`VerifiedSinglePoints.cut`);
- every other part has a way around it (`VerifiedSinglePoints.avoid`).

**Report.**
- A pass names the single points: `2 single points of failure between "grid" and "pump":
  "panel", "cable 3"`. Or it says there are none.
- With `redundant`, a refusal names them and suggests a link around each, between the parts
  just before and after it on a route.
- If no route joins the source and the target at all, it says so.

**Size.** The check stays fast on large networks: 30,000 parts in a few seconds. It never
compares every pair of parts.

Schema: [`schemas/single-points.schema.json`](../schemas/single-points.schema.json);
definitions: `Englib/Practice/SinglePoints.lean`, `Englib/Cert/Practice/SinglePoints.lean`.

# Calibration-chain certificates

A workshop gauge is checked against a better gauge. That one was checked against a better one
still, up to a national standard. Each step adds some uncertainty. The steps add up in squares:
after a step, the uncertainty is `√(s₀² + … + sₖ²)`, times a coverage factor (2 for about 95%).

A `calibration-chain` certificate gives `unit`, `coverage` and `steps`, from the reference down.
Each step has a `name`, the uncertainty `u` it adds, and an optional `limit`.

**What it proves** (`VerifiedCalibrationChain.within`): at every step with a limit, the
uncertainty built up so far is within it.

**Report.**
- A fail names the step and what to change: `at "workshop gauge blocks" (step 3), the expanded
  uncertainty is 0.6088 µm, more than the 0.5 µm allowed. Fix: bring the uncertainty this step
  adds down to 0.2447 (now 0.3), or use a better reference before it`. When the earlier steps
  already use up the limit, it says so.
- A pass names the step closest to its limit and the uncertainty at the end of the chain.

Schema: [`schemas/calibration-chain.schema.json`](../schemas/calibration-chain.schema.json);
definitions: `Englib/Practice/CalibrationChain.lean`,
`Englib/Cert/Practice/CalibrationChain.lean`.

# Uncertainty-budget certificates

A measurement is never exact. Each source of error (the reference, the instrument's resolution,
the temperature, repeated readings) adds a *standard uncertainty* `u`. Independent sources add
up as `√(Σ (c u)²)`, where `c` (`sensitivity`, default 1) says how much the result moves per unit
of that source. The *expanded uncertainty* multiplies this by a coverage factor `k` (2 gives
about 95%). This is the usual GUM method.

An `uncertainty-budget` certificate gives `quantity`, `unit`, `coverage` (`k`), `limit` (the
largest expanded uncertainty allowed) and `sources` (`name`, `u`, optional `sensitivity`). A
rule like "the uncertainty is at most a quarter of the tolerance" is `limit` = tolerance / 4.

**What it proves**: `k √(Σ (c u)²) ≤ limit`. It is checked on squares, so it is exact.

**Report.** On a pass: the expanded uncertainty and the share of the biggest sources. On a
fail, also the source to improve and its target: `Fix: bring repeatability down to 0.0037 (now
0.004), the others as they are`.

Schema: [`schemas/uncertainty-budget.schema.json`](../schemas/uncertainty-budget.schema.json);
definitions: `Englib/Practice/UncertaintyBudget.lean`,
`Englib/Cert/Practice/UncertaintyBudget.lean`.

# Bolt certificates

A `bolts` certificate names the bolts the way they are sold: `thread` (`"M12"`, or
`"M12x1.25"` for a fine pitch), `class` (`"8.8"`), `count`, the `load` pulling along them (N)
and the `safetyFactor` from the rule followed (named in `rule`). Thread and class must be in
Englib's catalogs.

**What it proves**: the load is at most `count × stress area × yield strength / safety
factor`, with the stress area `π/4 (d − 0.9382 P)²` from the catalog's diameter and pitch.
Tension only, shared equally: no shear, bending, prying, fatigue, nut or thread stripping.

**Report.** On a fail, three real choices that hold:
`Fix: 4 × M16 class 8.8 or 4 × M12 class 10.9 or 5 × M12 class 8.8`. Fixes use first-choice
sizes. On a pass, the share used and a smaller size that would also hold. A size that does not
exist is refused with its neighbours: `"M13" is not a standard metric thread; the nearest
standard sizes are M12 and M14`.

**Catalogs.** Thread sizes and pitches: ISO 261/262 as listed on Wikipedia. Strength classes:
read from their names (class `a.b`: tensile `100a` MPa, yield `10ab` MPa), the common rule;
the standard's minimums differ slightly for some sizes. Both are marked as secondary sources,
still to be checked against the standards.

Schema: [`schemas/bolts.schema.json`](../schemas/bolts.schema.json); definitions:
`Englib/Mechanical/Machine/Fasteners.lean`, `Englib/Cert/Mechanical/Machine/Bolts.lean`.

# Testability certificates

A `testability` certificate lists the `faults` a system should find, and the `tests` (each
with a `name` and the faults it `sees`).

**What it proves**: every fault is seen by at least one test.

**What it does not prove**: that a test really sees what it lists. Show that with the tests
themselves, for example by causing each fault on purpose.

**Report.** On a fail, the faults no test sees: `2 of 6 faults are seen by no test: "heater
wire cut", "door switch broken"`. On a pass, the faults that no test tells apart (the same
tests see them), so a failed test does not say which one happened: `"memory error" and "clock
drift"`. That part is advice, not proved.

**Telling faults apart** (optional `"isolate": true`). The check then also proves that every
two faults are told apart: some test sees one and not the other
(`VerifiedTestability.told_apart`). So when tests fail, the pattern of failed tests points to
one fault. If two faults are seen by exactly the same tests, it refuses and names them: `some
faults cannot be told apart: ... "memory error" and "clock drift". Fix: add a test that sees one
of each group and not the others`. Even without `isolate`, a pass says when this holds, with
its proof. The check does not compare every pair of faults, so it stays fast on large tables.

Schema: [`schemas/testability.schema.json`](../schemas/testability.schema.json); definitions:
`Englib/Practice/Testability.lean`, `Englib/Cert/Practice/Testability.lean`.

# Fault-spread certificates

A fault in one part can cause a fault in another. A `fault-spread` certificate lists the
`parts` and the `arrows` between them: `["cable", "battery"]` means a fault in the cable can
cause one in the battery. A part may be marked:

- `start`: a fault can start here;
- `barrier`: a fault reaching it goes no further (a fuse, a fire wall, a watchdog);
- `hazard`: a fault must never reach it.

**What it proves**: no fault that starts at a `start` part can reach a `hazard`, following the
arrows and stopping at barriers.

**What it does not prove**: that every way a fault can spread is drawn, or that each barrier
works. These stay under "evidence still needed".

**Report.** On a fail, the path the fault takes: `a fault can reach the hazard "battery":
controller software → display → cable → battery. Fix: put a barrier on this path (a fuse, a
wall, a watchdog), or remove one of its arrows`.

The checker finds every part a fault can reach, then checks in one pass that this set is closed
along the arrows and holds no hazard. The proof rests on that check, so large networks are fine.

Schema: [`schemas/fault-spread.schema.json`](../schemas/fault-spread.schema.json); definitions:
`Englib/Practice/FaultSpread.lean`, `Englib/Cert/Practice/FaultSpread.lean`.

# Operating-range certificates

Each part is made for a range of conditions: temperature, humidity, altitude, vibration. The
place where it is used has its own range. The part fits when its range covers the place's.

An `operating-range` certificate gives `zones` (places, each with `conditions`: `condition`,
`unit`, `lo`, `hi`) and `parts` (each with `name`, `zone` and `ratings`: `condition`, `lo`,
`hi`, in the zone's unit). A part must have a rating for every condition of its zone.

**What it proves**: for every part and every condition of its zone, every value the zone reaches
is within the part's rating. One condition at a time: combined limits (hot *and* humid) need
their own model.

**Report.** On a pass: the rating with the least room. On a fail: each part and condition that
does not fit, and the rating needed: `U1 microcontroller (temperature): inside the box goes down
to -20 °C, below its rated 0 °C. Fix: a part rated from -20 to 70 °C, or a milder place`.

Schema: [`schemas/operating-range.schema.json`](../schemas/operating-range.schema.json);
definitions: `Englib/Practice/OperatingRange.lean`, `Englib/Cert/Practice/OperatingRange.lean`.

# Derating certificates

Designers keep each part well below its rating: for example at most 50% of a resistor's rated
power. The share allowed is the *derating factor*, from the rule they follow (named in `rule`).

A `derating` certificate lists `parts`. Each entry is one rated value of one part: `name`,
`quantity` (such as `"power"`), `unit`, `rating` (from the datasheet), `load` (the worst case
in the design), `factor` (`1/2` = 50%) and optionally `status`: `active`, `nrnd` (not
recommended for new designs) or `obsolete` (no longer made). A part rated for power and voltage
appears twice.

**What it proves**: every load is at most the factor times the rating, so also within the
rating.

**Status.** An `nrnd` or `obsolete` part gives a warning. With `"strict": true` it is refused.

**Parts by number.** Instead of `rating`, give `"part": "1N4004"`: the rating is read from
Englib's catalog of common parts (1N4001–1N4007, 1N4148, BC548, 2N2222A, 2N2907, NE555; units
V, A, W, °C). A part that fails is offered the first part of the same kind that passes:
`D1 (voltage) carries 400 V, more than the 320 V allowed (80% of 400 V). Fix: use a 1N4005
(600 V)`. The proposed part is checked only for the rating that failed: check its others too.
The catalog quotes makers' datasheets through Wikipedia; a real part may differ by maker.

**Second sources.** On a pass, the report names, for each catalog part, another catalog part of
the same kind that passes all of its checks too, as a backup if the first stops being made:
`other catalog parts that also pass: D1 (1N4004): 1N4005, Q1 (BC548): 2N2222A`.

**Report.** On a pass: the part closest to its derated rating. On a fail: each part over it and
the rating needed: `C12 (voltage) carries 15 V, more than the 12.5 V allowed (50% of 25 V) (20%
too high). Fix: a part rated at least 30 V`.

Schema: [`schemas/derating.schema.json`](../schemas/derating.schema.json); definitions:
`Englib/Practice/Derating.lean`, `Englib/Cert/Practice/Derating.lean`.

# FMEA certificates

An FMEA lists how each part can fail. Each failure mode gets three ratings, from 1 to `scale`:
`severity` (how bad), `occurrence` (how likely) and `detection` (how hard to see in time;
high is hard). Their product is the *risk number*.

An `fmea` certificate gives `scale`, `severityLevel` and `rpnLevel` (from the method or
standard followed, named in `method`), the `parts`, and the `modes`. Each mode has `part`,
`mode`, `effect`, the three ratings, and optionally `action` and `after` (the ratings expected
after the action).

**What it proves**:
- every part has at least one failure mode;
- every rating is on the scale;
- every mode with a severity or risk number at or above its level has an action;
- where `after` is given, the risk number after the action is below its level.

**What it does not prove**: that every way a part can fail is listed, that the ratings are
right, or that an action works. These stay under "evidence still needed".

**Report.** On a pass: the modes with the highest risk numbers. On a fail, every problem:
`the part "pipe" has no failure mode; "valve" sticks closed needs an action: severity 9
(level 9); "flow sensor" reads high: after the action the risk number is still 105 (level
100): the action is not enough`.

Schema: [`schemas/fmea.schema.json`](../schemas/fmea.schema.json); definitions:
`Englib/Practice/FMEA.lean`, `Englib/Cert/Practice/FMEA.lean`.

# Budget certificates

A `budget` follows one quantity that adds up, such as mass, power or cost, over a tree of
subsystems. It gives the `quantity` (such as `"mass"`), its `unit` (such as `"kg"`) and the
`items`. Each item has:

- `name`, unique;
- `parent`: the item it belongs to (none for a top item). A parent comes before its parts;
- `own`: its own value, not counting its parts (cables, brackets, the box itself);
- `margin` (optional): a fraction added for what is not yet known (`1/5` adds 20%);
- `allocation` (optional): the most it may use;
- `total` (optional): the total the producer computed. It must match.

**What it proves**:
- every item's total (own value with margin, plus its parts) is within its allocation;
- the shares given to its parts (their allocation, or their total if they have none), plus its
  own value, fit within its allocation;
- nothing is counted twice or missed: the top totals add up to every own value with margin.

The check runs in one pass over the items, so large trees are fine.

**Report.** On a pass: the top totals and the item that uses the most of its allocation, with
the room left. On a fail: each item over its allocation, how much to cut, and its biggest part.
Example: `"power" uses 67.35 kg, more than its 60 kg (12.3% too high): cut 7.35 kg; its biggest
part is "battery" (57.75 kg)`.

Schema: [`schemas/budget.schema.json`](../schemas/budget.schema.json); definitions:
`Englib/Practice/Budget.lean`, `Englib/Cert/Practice/Budget.lean`.

# Requirements certificates

A `requirements` certificate lists what a system must do, and for each requirement its proof.
Each item of `requirements` has:

- `id`, unique, and `text`, the requirement in words;
- `parent` (optional): the requirement it is split from, listed before it;
- `evidence` (optional): a list. Each piece has a `method` and a `ref`:
  - `certificate`: an Englib certificate file, relative to this file. **It is checked too**;
  - `test`, `analysis`, `inspection` or `demonstration`: the reference of the report, with
    a `status`: `passed`, `failed` or `open`.

**What it proves**: every requirement leads down to passing evidence: it has some itself, or it
is split into requirements that do, at every level. A failed piece of evidence or a failing
certificate refuses the whole file.

**What it does not prove**: that a test report is right, or that the evidence shows what the
requirement means. Evidence other than certificates is listed under "evidence still needed".

**Report.** On a fail, it lists the requirements not shown yet and why: `2 of 6 requirements
are not shown yet: R3 "The battery lasts 4 hours" (its test T-15 is still open); R4 "The rover
fits in a 2 m box" (no evidence)`.

Schema: [`schemas/requirements.schema.json`](../schemas/requirements.schema.json); definitions:
`Englib/Practice/Requirements.lean`, `Englib/Cert/Practice/Requirements.lean`.

# Cable certificates

A `cables` certificate gives, for each circuit, `resistivity` (Ω mm²/m at the working temperature),
`length` (m), `current` (A), `area` (mm²) and `maxDrop` (V). Single phase, out and back: the drop is
`2 L I ρ / A`. Schema: [`schemas/cables.schema.json`](../schemas/cables.schema.json).

**What it proves**: every circuit is within its limit, also for any shorter length or smaller
current; when it fails, the checker gives the smallest section that would pass.

# Solar string certificates

A `pv-string` certificate gives `inverterMax` (V), `voc` (V, one module at `tref`), `beta` (1/K),
`tref` and `tmin` (°C) and `modules` (a whole number). Schema:
[`schemas/pv-string.schema.json`](../schemas/pv-string.schema.json).

**What it proves**: at any cell temperature from `tmin` up, the string voltage stays below the
limit (the voltage of silicon modules rises as they get colder). When it fails, the checker says how
many modules fit.

# Erlang certificates

An `erlang` certificate gives `traffic` (erlangs), `lines` (a whole number) and `target` (largest
share of blocked calls). Schema: [`schemas/erlang.schema.json`](../schemas/erlang.schema.json).

**What it proves**: with these lines, or any more, the share of blocked calls (Erlang B) stays below
the target. When it fails, the checker suggests a number of lines that is enough.

# Clash certificates

A `clash` certificate gives the lowest (`lo`) and highest (`hi`) corners of boxes, three coordinates
each, and the list `clashes` of pairs of box numbers (from 0). Schema:
[`schemas/clash.schema.json`](../schemas/clash.schema.json).

**What it proves**: the list is exactly right: two boxes not listed share no point, and two boxes
listed share one. Boxes are only the bounding boxes of the real elements.

# Fibre certificates

A `fibre` certificate gives `power` (dBm), `attenuation` (dB/km), `length` (km), `losses` (dB, splices and connectors), `sensitivity` (dBm) and `margin` (dB). Schema:
[`schemas/fibre.schema.json`](../schemas/fibre.schema.json).

**What it proves**: the received power is at least the sensitivity plus the margin, also for any shorter link. When it fails, the checker gives the longest link that works.

# Joist certificates

A `joists` certificate gives, for each simply supported joist, `load` (N/m), `span` (m), `modulus` (Pa), `inertia` (m⁴) and `ratio` (the limit is `span / ratio`). Schema:
[`schemas/joists.schema.json`](../schemas/joists.schema.json).

**What it proves**: each joist bends less than its limit, also under any smaller load. Only the bending is checked, not the strength.

# Reverberation certificates

A `reverberation` certificate gives `volume` (m³), one `coefficient` (0 to 1) and one `area` (m²) per surface, and `maxTime` (s). Schema:
[`schemas/reverberation.schema.json`](../schemas/reverberation.schema.json).

**What it proves**: the reverberation time by Sabine's formula is at most `maxTime`, also when any surface absorbs more. When it fails, the checker gives the absorption needed.

# Vessel certificates

A `vessel` certificate gives `pressure`, `radius` (mean), `thickness`, `ratio` (the thin-wall range: radius at least `ratio` thicknesses) and `allowable` (stress), in consistent units. Schema:
[`schemas/vessel.schema.json`](../schemas/vessel.schema.json).

**What it proves**: the hoop and axial stresses are at most the allowable one. A wall too thick for the thin-wall formulas is refused.

# Retaining wall certificates

A `retaining-wall` certificate gives, for one metre of wall, `k` (largest earth pressure coefficient), `soil` (kN/m³), `height` (m), `weight` (kN), `arm` (m, from the toe), `friction` and `factor` (at least 1). Schema:
[`schemas/retaining-wall.schema.json`](../schemas/retaining-wall.schema.json).

**What it proves**: with the factor, the wall neither slides nor tips over, for any pressure coefficient up to `k`. Bearing, water and earthquakes are not checked.

# Crack certificates

A `crack` certificate gives `shape` (factor `Y`), `stress` (MPa), `size` (crack depth, m) and `toughness` (`K_IC`, MPa √m). Schema:
[`schemas/crack.schema.json`](../schemas/crack.schema.json).

**What it proves**: `Y σ √(π a) ≤ K_IC`, also for any smaller stress or crack. When it fails, the checker gives the largest crack allowed at that stress.

# Bearing certificates

A `bearing` certificate gives `rating` (`C`), `exponent` (a whole number, 3 for balls), one `turns` (millions) and one `load` per part of the duty, and `maxDamage` (usually 1). Schema:
[`schemas/bearing.schema.json`](../schemas/bearing.schema.json).

**What it proves**: the share of the rated life used by the whole duty is at most `maxDamage`, also for any smaller loads. The rated life is statistical: some bearings fail earlier.

# Weight and balance certificates

A `weight-balance` certificate gives one `mass` (kg) and one `arm` (m from the datum) per item, the `forward` and `aft` limits (m) and `maxMass` (kg). Schema:
[`schemas/weight-balance.schema.json`](../schemas/weight-balance.schema.json).

**What it proves**: the total mass is at most `maxMass` and the centre of gravity lies between the limits.

# Hazard certificates

A `hazard` certificate gives one `conc` and one `rfd` (reference dose) per chemical, and the exposure: `intake`, `frequency`, `duration`, `bodyWeight`, `averaging`. Schema:
[`schemas/hazard.schema.json`](../schemas/hazard.schema.json).

**What it proves**: the sum of the hazard quotients is at most 1, also for any lower concentrations. It screens a site; it does not prove that the site is safe.

# Parcel area certificates

A `parcel-area` certificate gives the corners `x`, `y` (m, in order around the parcel) and the `area` claimed (m²). Schema:
[`schemas/parcel-area.schema.json`](../schemas/parcel-area.schema.json).

**What it proves**: the area is exactly half the shoelace sum, wherever the origin of the grid is.

# ALD certificates

An `ald` certificate gives `target` (nm), `growth` (nm per cycle) and `cycles`. Schema:
[`schemas/ald.schema.json`](../schemas/ald.schema.json).

**What it proves**: the film is at least the target, and the recipe uses at least the fewest cycles that work.

# Irrigation certificates

An `irrigation` certificate gives `kc`, `et0` (mm), `rain` (mm, effective), `efficiency` (0 to 1) and `applied` (mm). Schema:
[`schemas/irrigation.schema.json`](../schemas/irrigation.schema.json).

**What it proves**: the water reaching the crop plus the rain covers its need; the water applied is at least the gross need.

# Aeration certificates

An `aeration` certificate gives `kla` (1/h), `saturation` (mg/L), `uptake` (mg/(L h)) and `minimum` (mg/L). Schema:
[`schemas/aeration.schema.json`](../schemas/aeration.schema.json).

**What it proves**: the steady oxygen level is at least the minimum, also for any lower demand. When it fails, the checker gives the `kLa` needed.

# Remediation certificates

A `remediation` certificate gives `start` and `target` levels (same unit), `rate` (1/day) and `time` (days). Schema:
[`schemas/remediation.schema.json`](../schemas/remediation.schema.json).

**What it proves**: at that time, and at any later time, `start e^(-rate time) ≤ target`. The logarithm is bounded exactly, so no floating point is used.

# Following certificates

A `following` certificate gives `speed` (m/s), `reaction` (s), `leaderBraking` and `followerBraking` (m/s²) and `gap` (m). Schema:
[`schemas/following.schema.json`](../schemas/following.schema.json).

**What it proves**: if the car in front brakes at once, the car behind still stops before the place where the car in front stops. The car behind must brake at least as hard.

# Ramp certificates

A `ramp` certificate gives `rise` (m), `run` (m) and `maxSlope` (rise over run, from the rule that applies). Schema:
[`schemas/ramp.schema.json`](../schemas/ramp.schema.json).

**What it proves**: the ramp is at least as long as the shortest one allowed. When it fails, the checker gives that length.

# Capacity certificates

A `capacity` certificate gives one `capacity` and one `demand` per item, in the same unit for each item. Schema:
[`schemas/capacity.schema.json`](../schemas/capacity.schema.json).

**What it proves**: every utilization is at most 1 and every margin is not negative.

# Draught certificates

A `draught` certificate gives `draught` (m) measured in water of `density` (kg/m³), the `lowestDensity` on the route and `maxDraught` (m). Schema:
[`schemas/draught.schema.json`](../schemas/draught.schema.json).

**What it proves**: in any water at least as dense as `lowestDensity`, the draught is at most `maxDraught`. Wall-sided hull; not a load line survey.

# Loan certificates

A `loan` certificate gives `amount`, `rate` (per period), `periods` and `payment`. Schema:
[`schemas/loan.schema.json`](../schemas/loan.schema.json).

**What it proves**: after the last payment nothing is owed. When it fails, the checker gives the payment needed.

# Traverse certificates

A `traverse` certificate gives the measured `legs` (eastings or northings, m), their `lengths` (m) and the `corrected` values. Schema:
[`schemas/traverse.schema.json`](../schemas/traverse.schema.json).

**What it proves**: each corrected value is the Bowditch value, so the corrected legs sum to exactly zero. It does not find a blunder in the measurements.

# Runoff certificates

A `runoff` certificate gives one `coefficient` and one `area` per surface, and the `limit`. Schema:
[`schemas/runoff.schema.json`](../schemas/runoff.schema.json).

**What it proves**: the composite coefficient `∑ Cⱼ Aⱼ / ∑ Aⱼ` is at most the limit.

# Compost certificates

A `compost` certificate gives one `mass` (kg), `carbon` and `nitrogen` fraction per ingredient, and the range `low` to `high`. Schema:
[`schemas/compost.schema.json`](../schemas/compost.schema.json).

**What it proves**: the ratio `∑ mᵢ cᵢ / ∑ mᵢ nᵢ` lies between `low` and `high`.

# Conveyor certificates

A `conveyor` certificate gives the bulk `density` (kg/m³), the filled cross-section `area` (m²), the belt `speed` (m/s) and the `demand` (kg/s). Schema:
[`schemas/conveyor.schema.json`](../schemas/conveyor.schema.json).

**What it proves**: `ρ A v` is at least the demand, so the speed is at least `Q / (ρ A)`.

# Torsion box certificates

A `torsion-box` certificate gives the `torque` (N·m), the enclosed `area` (m²), the wall `thickness` (m) and the `allowable` shear stress (Pa). Schema:
[`schemas/torsion-box.schema.json`](../schemas/torsion-box.schema.json).

**What it proves**: the stress `T / (2 A t)` is at most the allowed one (Bredt). Buckling of the wall is not checked.

# PCR certificates

A `pcr` certificate gives the `initial` copies, the `efficiency` of a cycle (1 means doubling), the number of `cycles` and the `target`. Schema:
[`schemas/pcr.schema.json`](../schemas/pcr.schema.json).

**What it proves**: `N₀ (1 + e)ⁿ` is at least the target, also with more cycles or a higher efficiency.

# Bragg mirror certificates

A `bragg` certificate gives the design `wavelength` (nm), and one `index` and one `thickness` (nm) per layer. Schema:
[`schemas/bragg.schema.json`](../schemas/bragg.schema.json).

**What it proves**: each thickness is exactly `w / (4 n)`, so each optical thickness is `w / 4`.

# Sprayer certificates

A `sprayer` certificate gives the total nozzle `flow` (m³/s), the `speed` (m/s), the swath `width` (m) and the `maxRate` (m³ per m²; 1 L/ha is 10⁻⁷ m³/m²). Schema:
[`schemas/sprayer.schema.json`](../schemas/sprayer.schema.json).

**What it proves**: the rate `q / (v w)` is at most `maxRate`.

# Stall certificates

A `stall` certificate gives the `weight` (N), the air `density` (kg/m³), the wing `area` (m²), the largest `liftCoefficient` and the `speed` (m/s). Schema:
[`schemas/stall.schema.json`](../schemas/stall.schema.json).

**What it proves**: the lift `½ ρ V² S C_L` is at least the weight, so `V² ≥ 2 W / (ρ S C_L)`.

# Sterilization certificates

A `sterilization` certificate gives the `initial` number alive, the number of decimal `reductions` and the `target`. Schema:
[`schemas/sterilization.schema.json`](../schemas/sterilization.schema.json).

**What it proves**: `N₀ / 10ⁿ` is at most the target, also with more reductions.

# Deadweight certificates

A `deadweight` certificate gives the `displacement` at the load line, the `lightship`, the `consumables` and the `cargo` (all in t). Schema:
[`schemas/deadweight.schema.json`](../schemas/deadweight.schema.json).

**What it proves**: lightship, consumables and cargo weigh at most the displacement. Strength and stability are separate checks.

# Grade certificates

A `grade` certificate gives the `mass` (kg), `gravity` (m/s²), the `rolling` coefficient, the `grade` (rise over run) and the `force` at the wheels (N). Schema:
[`schemas/grade.schema.json`](../schemas/grade.schema.json).

**What it proves**: `m g (f + s)` is at most the force, so `s ≤ F / (m g) − f` (small grades).

# Biogas certificates

A `biogas` certificate gives the volatile `solids` fed (kg), the `methaneYield` (m³/kg), the `heatingValue` (MJ/m³) and the `energy` needed (MJ). Schema:
[`schemas/biogas.schema.json`](../schemas/biogas.schema.json).

**What it proves**: `VS B H` is at least the energy needed.

# Contour certificates

A `contour` certificate gives the heights `z1` and `z2` (m), the `fraction` of the way and the `height` claimed. Schema:
[`schemas/contour.schema.json`](../schemas/contour.schema.json).

**What it proves**: the height is exactly `z1 + (z2 − z1) t` with `0 ≤ t ≤ 1`, so it lies between `z1` and `z2`.

# Break-even certificates

A `break-even` certificate gives the `price` and `variableCost` per unit, the `fixedCost` and the planned `quantity`. Schema:
[`schemas/break-even.schema.json`](../schemas/break-even.schema.json).

**What it proves**: the quantity is at least `F / (p − v)`, so the profit is not negative.

# Scaffold certificates

A `scaffold` certificate gives the oxygen level at the open face, the `consumption` rate, the `diffusivity` and the `thickness`, in consistent units. Schema:
[`schemas/scaffold.schema.json`](../schemas/scaffold.schema.json).

**What it proves**: `L² ≤ 2 D C₀ / Q`, so the oxygen level is not negative at any depth (steady state, far face sealed).

# Thermal shock certificates

A `thermal-shock` certificate gives the Young `modulus` (Pa), the thermal `expansion` (1/K), the `poisson` ratio, the temperature `jump` (K) and the `strength` (Pa). Schema:
[`schemas/thermal-shock.schema.json`](../schemas/thermal-shock.schema.json).

**What it proves**: the stress `E α ΔT / (1 − ν)` is at most the strength.

# Motion profile certificates

A `motion-profile` certificate gives the `distance` (m), the cruise `speed` (m/s), the `acceleration` (m/s²) and the `time` allowed (s). Schema:
[`schemas/motion-profile.schema.json`](../schemas/motion-profile.schema.json).

**What it proves**: the move reaches the cruise speed (`v²/a ≤ d`) and ends by `d / v + v / a ≤ T`.

# Divider certificates

A `divider` certificate gives the `supply` (V), the ranges `r1Low`–`r1High` and `r2Low`–`r2High` of the two resistors (Ω) and the output window `low`–`high` (V). Schema:
[`schemas/divider.schema.json`](../schemas/divider.schema.json).

**What it proves**: for any resistances in their ranges the output `V R₂ / (R₁ + R₂)` lies in the window (worst case).

**Standard parts (optional).** Resistors are sold only in certain values, the E series
(IEC 60063). Add `"series": "E24"` (or E6, E12, E48, E96) to say which series you buy from.

- If the middle of a resistor's range is not a value of that series, the report warns:
  "R2 = 5 kΩ is not an E96 value (nearest: 4.99 kΩ or 5.11 kΩ)".
- With `"strict": true`, that warning becomes a refusal.
- If the output leaves the window, the refusal proposes two real parts, each with its series'
  usual tolerance: "Fix with E96 parts: R1 = 10 kΩ and R2 = 4.99 kΩ (E96, ±1%)". If no pair
  of the series fits, it tries a series with a tighter tolerance.

The series values come from a public secondary source and still have to be checked against
the standard itself (`Electronics.ESeries`).

# Recycling certificates

A `recycling` certificate gives one `recycled` and one `generated` mass per stream, and the `target` rate. Schema:
[`schemas/recycling.schema.json`](../schemas/recycling.schema.json).

**What it proves**: the total recycled is at least the target times the total generated.

# Risk reserve certificates

A `risk-reserve` certificate gives one `probability` and one `cost` per risk, and the `reserve`. Schema:
[`schemas/risk-reserve.schema.json`](../schemas/risk-reserve.schema.json).

**What it proves**: the expected cost `∑ pᵢ cᵢ` is at most the reserve. This is a common basis, not a bound on what can happen.

# Landauer certificates

A `landauer` certificate gives the conductance quantum `G₀` (S), one `transmission` per channel and the `required` conductance (S). Schema:
[`schemas/landauer.schema.json`](../schemas/landauer.schema.json).

**What it proves**: `G₀ ∑ Tᵢ` is at least the requirement, and the requirement is at most `N G₀`.

# Linear system certificates

A `linear-system` certificate gives the matrix `K`, the right-hand side `f`, the answer `v` of the solver, and optionally a matrix `R` close to the inverse of `K` and a `limit` for each `|uᵢ|`. Without `R` the checker uses the inverse of the diagonal of `K`. Schema:
[`schemas/linear-system.schema.json`](../schemas/linear-system.schema.json).

**What it proves**: the exact solution of `K u = f` exists, every entry is within `ρ / (1 − q)` of `v` (computed exactly from the residual), and every `|uᵢ|` is within its limit.

**Size.** `K` and `R` are full matrices, so the work grows with `n³`. Use `sparse-system` for
large models.

# Sparse system certificates

A `sparse-system` certificate is for large models `K u = f` whose matrix is sparse, symmetric
and positive definite: finite element models, heat and flow networks. It gives:

- `K`: the rows of `K`, each as a flat list `[column, numerator, column, numerator, …]`, over
  one denominator `den` (columns count from 0);
- `f` and `v`: the right-hand side and the solver's answer, as `{"den": …, "num": [...]}`;
- `mu`: a number `μ > 0` (as `{"num": …, "den": …}`);
- `factor`: the columns of a rounded Cholesky factor `L` of `K − μ' I` (for some `μ' > μ`), each
  as `[row, numerator, …]`, over one denominator `den`;
- `limit` (optional): the largest `|uᵢ|` allowed.

Schema: [`schemas/sparse-system.schema.json`](../schemas/sparse-system.schema.json).

**How it is checked.** The checker forms the leftover `E = K − μ I − L Lᵀ` exactly (scaled to
whole numbers) and checks that every diagonal entry of `E` is at least the sum of the sizes of
the other entries in its row (counting each entry off the diagonal half in its row and half in
its column). Then `E` never gives a negative energy, so `xᵀ K x ≥ μ |x|²` for every `x`: `K` is
at least `μ` stiff in every direction. From the residual `r = f − K v` follows the bound on the
error (`Englib.SparseSolve.solveOk_sound`).

**What it proves**: the exact solution of `K u = f` exists; in every entry it is within
`|r| / μ` of `v`, and `|uᵢ|` is within its limit.

**Size.** The work grows with the size of the factor: for a model on a flat grid ordered by
nested dissection (what the Python producer does), about `n^1.5`. A plate with 10,000 unknowns
checks in about 15 s with the native checker `englib-check-fast`
(`lake build englib-check-fast`), and in a few minutes with `scripts/englib-check`. Models of
solids (3D) have much larger factors.

**Error messages** name the failing part: `factor: K − mu I − L Lᵀ is not diagonally dominant`
(`K` is not that stiff, or the factor has too few digits), or `entry i: |v| plus the error bound
is …; the limit is …`.

**Producer**: `englib_cert.sparse_system_certificate(entries, f, v, limit=...)`. Example:
[`examples/python/sparse_system_plate.py`](../examples/python/sparse_system_plate.py).

# Plastic collapse certificates

A `plastic-collapse` certificate gives the equilibrium matrix `A` (degrees of freedom × members), the member `capacity`, the load pattern `p`, a static solution (`factor` and member forces `s`), a mechanism `v` and the `required` factor. Schema:
[`schemas/plastic-collapse.schema.json`](../schemas/plastic-collapse.schema.json).

**What it proves**: forces within capacity carry `required × p`, and no static factor exceeds the factor of the mechanism, so the collapse factor lies between `factor` and that of `v`. Rigid, perfectly plastic members; buckling is not checked.

# Optimal plan certificates

An `lp-optimal` certificate gives the constraints `A x ≥ b`, `x ≥ 0`, the costs `c`, the plan `x`, the prices `y` (dual solution) and the `gap`. Schema:
[`schemas/lp-optimal.schema.json`](../schemas/lp-optimal.schema.json).

**What it proves**: `x` meets the constraints, `y` are valid prices, and no plan is cheaper than `x` by more than `gap`.

# Load combination certificates

A `combinations` certificate gives, for each check point, the `effects` of each action alone, the `low` and `high` factor of each action, and the `capacity` of each point. Schema:
[`schemas/combinations.schema.json`](../schemas/combinations.schema.json).

**What it proves**: for every combination with each factor in its range, the effect at every point is at most its capacity in size. The worst combination is found exactly, not by trying cases.

# Robust check certificates

A `robust` certificate gives:

- a `formula`: a tree of inputs, numbers and the operations `add`, `sub`, `mul`, `div`, `neg`,
  `pow`, `sqrt`, `exp`, `log`, `sin`, `cos`, `atan` and `asin` (angles in radians), the number `{"op": "pi"}`, and
  tables `{"op": "table", "args": [a], "points": [[x, y], ...]}` read by linear interpolation (the
  `x` must increase, and the range of `a` must lie within the table), and tables of two inputs
  `{"op": "table2", "args": [a, b], "rows": [{"at": y, "points": [[x, z], ...]}, ...]}`: each
  row sits at one value `y` of `b` and is read at `a`; between two rows the value is read on the
  straight line between them (the `y` must increase, and the ranges of `a` and `b` must lie within
  the table), and curve tables `{"op": "curve", "args": [a], "points": [[x, y, slope], ...]}`
  read on a smooth curve: between two points, the cubic that has the given values and slopes at
  both ends (the `x` must increase, and the range of `a` must lie within the table), and curve
  tables of two inputs `{"op": "curve2", "args": [a, b], "rows": [{"at": y, "points": [[x, z,
  slope along x], ...], "ySlopes": [[x, slope along y, its slope along x], ...]}, ...]}`: each row
  is a curve along `x` (read at `a`), and between two rows the value follows the cubic along `y`
  that has the rows' values and slopes along `y` at both ends (at least two rows; the ranges of
  `a` and `b` must lie within the table, as for `table2`);
- the `inputs`, each with its range `lo` to `hi`;
- the limits `low`, `high` or both;
- optionally `split`: how many times the checker may cut the ranges in half (default 12).

In Python, build the formula with `inp(i)`, the usual operators, `sqrt`, `exp`, `log`, `sin`,
`cos`, `tan`, `atan`, `asin`, `acos`, `PI` and `table(f, points)`. Schema:
[`schemas/robust.schema.json`](../schemas/robust.schema.json).

**What it proves**: for every real value of the inputs in their ranges, the formula stays within
the limits. The checker works out a range for the formula with exact fractions. If that range is
too wide, it tries a second range: the value at the centre of the box, plus each input's slope
range times how far that input can move from the centre (the mean-value form). It keeps the
overlap of the two. If that is still too wide, it cuts an input range in half (the one whose cut
narrows the result most) and checks each piece, up to 4096 pieces.

Before it cuts, the checker fixes some inputs at one end of their range. If the formula only rises
as an input grows, its lowest value has that input at the low end, so the input is fixed there
(and the other way round for the highest value). To see that the formula only rises, the checker
looks at the sign of its slope. For a positive formula it also looks at the slope of its
logarithm, where products become sums: `x e^(−x y)` becomes `log x − x y`. The two parts of a
product then no longer hide each other, so the sign is often clear when the plain slope's range
is not. An even power such as `(k − m w²)²` is never given a range below 0.

**Margins** (`"margins": true`). After the check passes, the checker also says:

- how far the result stays from each limit;
- how far each input range can grow, one at a time, before a limit is reached;
- which inputs change the result most over their range, biggest first.

Each margin is checked again, like the main claim (`RobustMargins.holds`). The effect of each
input comes from its slope range (`RobustMargins.slope`). Example:
`examples/python/robust_margins_beam.py`.

**When the check fails**, the checker says what to change. It gives the worst point it finds
that breaks a limit, then the smallest change of one input range that passes the check, for
example: `keep height m at 0.0578 or more (now down to 0.04)`. Each fix it names passed the same check, but it is only a suggestion: the engineer
decides.

# Potential network certificates

A `potential-network` certificate gives the number of `free` nodes, the potentials of the `fixed` nodes, the `branches` (nodes `a`, `b`, conductance `g`, optional flow `limit`), the `sources` at the free nodes and the solver potentials `v`; optionally `R` and a `nodeLimit` for each free node. The checker builds the network matrix itself. Schema:
[`schemas/potential-network.schema.json`](../schemas/potential-network.schema.json).

**What it proves**: the exact potentials exist, each is within a computed error bound of `v` and below its limit, and every branch flow is within its limit, error included.

# Buckling certificates

A `buckling` certificate gives the stiffness `K`, the geometric stiffness `KG` of the reference load, the `factor` claimed stable, and optionally a `trial` buckling shape and a `required` factor. An optional second-order check gives a load factor `level`, an extra `load` (a side load, or the forces that stand for an initial crookedness), the `displacement` of the solver and a `limit`. Schema:
[`schemas/buckling.schema.json`](../schemas/buckling.schema.json).

**What it proves**: `K − μ KG` is positive definite for every `μ` from 0 to `factor` (the energy criterion), by an exact `LDLᵀ` factorisation the checker computes itself. With a trial shape, the structure is also shown not stable at its Rayleigh quotient, so the critical factor is bracketed. With the second-order check: `(K − level KG) displacement = load` exactly and every displacement is at most `limit` in size; since the structure is stable at `level`, this displacement is the only solution. Not covered: yielding, cracking, large rotations, loads that turn with the structure.

**Higher buckling factors** (optional `modes`): claims `{"mode": k, "lo": a, "hi": b}`, "buckling
factor number `k` lies in `[a, b)`" (1 is the lowest; repeated factors count once each; `0 < a`).
The checker factorises `K − a KG` and `K − b KG` exactly. The number of negative pivots is the
number of buckling factors below that value (Sylvester's law of inertia,
`ModeCount.card_buckle`). It needs `K` positive definite and `KG` symmetric. Definitions:
`Englib/Cert/Core/BucklingModes.lean`. The Python helper `buckling_brackets` finds the ranges.
This says where the factors of the model lie, not how the structure behaves after buckling.

**Buckled shapes**: a claim can also carry a computed `shape` and a lowest `mac`. The checker then
needs the factor to be alone in its range (exactly `k − 1` factors below `lo`, `k` below `hi`).
It proves that the MAC between `shape` and the true buckled shape is at least `mac`. The MAC
here weighs by the stiffness: `(φᵀ K v)² / (vᵀ K v)` with `φᵀ K φ = 1`. The proof is the one for
vibration shapes (`ModeShape`), applied to the pair `(−KG, K)`. The Python helper
`buckling_shapes` gives such claims.

# Trajectory certificates

A `trajectory` certificate gives the path a solver computed for a system of differential equations `x' = F(t, x, p)`: the `equations` (one formula per name in `state`), the `parameters` and their ranges, the `times` and the solver's `states` at those times, optional `midStates` (the state at the middle of each step), the `startError` (how far the true start may be from the first state, as the largest difference of one value) and a `radius`. In each equation, inputs `0` to `n − 1` are the state values, input `n` is the time and the inputs after it are the parameters. `low` and `high` (optional; one entry per state value, `null` for none) are limits. Schema:
[`schemas/trajectory.schema.json`](../schemas/trajectory.schema.json).

**What it proves**: for every value of the parameters in their ranges and every true start within `startError`, the true solution stays near the path at every time, and within the limits. On each step the checker works out three numbers with exact fractions. The *defect*: how far the line is from solving the equations. The *rate*: how fast an error can grow within `radius` of the line. For each equation, it adds the highest slope in its own state value (below 0 when the value pulls itself back) and the sizes of the slopes in the other values. From these, the Grönwall bound gives the distance at the end of the step, which becomes the start distance of the next step. The distances must stay below `radius`. When the rate is below 0 (cooling, draining, mixing) the distance shrinks over time. For systems that swing (springs, control loops with overshoot), the rate is above 0 in this measure, even when the swing dies out. For them, give `coordinates`: two square matrices `P` and `Q` (rows first) with `x = P w` and `w = Q x`, chosen so that the swing becomes a turning in the new coordinates `w` (for a damped spring, the real and imaginary parts of its eigenvector). The checker proves `P Q = I` with exact fractions, rewrites the equations in `w`, and measures errors there as one length (Pythagoras). A damped turning shrinks in that length, so long runs pass. The errors are turned back into errors of each state value (through `P`) before the limits are checked. Instead of `coordinates`, a certificate can say `"findCoordinates": true`: the checker then finds them itself, from the linear system near the first state (a Lyapunov "bowl" that the motion runs down as fast as possible). It still proves everything as above. When a step fails, or passes but its error grows, the checker finds new coordinates at the start of that step and keeps them if the step then ends with a smaller error, or if errors grow more slowly in them (this lets systems that stiffen within each swing pass). The error is carried over to the new coordinates with a proof (`ODEMatrix.NodeOk`).

**Curved paths.** The checker joins the states of each step by a cubic curve. The curve goes through the start, the middle and the end of the step. The middle is the one in `midStates`; without `midStates`, the checker takes it from the slopes of the equations at both ends. The curve also has a cubic part, which is 0 at those three points; the checker chooses it so that the curve's slopes at the two ends match the equations on average. These choices only change how good the path is: the proof checks whatever path is chosen. A curve follows the true solution much better than a straight line, so far fewer steps are needed (the damped spring example passes with 100 steps).

**Bounding the miss.** The checker writes the miss as a formula of the time alone. Its bound is the miss at the middle of the step plus the miss's fastest change times half the step. The second part is rough, so the checker cuts the step in half, up to 4 times (16 pieces), and takes the bound on each piece. It stops cutting when that no longer lowers the bound by at least a quarter. With cubic paths and cuts, the damped spring's proved error went from 0.026 to 0.0015 with the same 100 steps. The number of cuts affects only speed and accuracy, never the proof.

# Root certificates

A `root` certificate gives a `formula` and `inputs` as for `robust`, and the number of the `unknown` input. The range of the unknown is where the solution lies. With `"unique": true` the checker also proves that the root is the only one in that range. Schema:
[`schemas/root.schema.json`](../schemas/root.schema.json).

**What it proves**: the formula has opposite signs at the two ends of the unknown range, for every value of the other inputs, and it is continuous in between, so it is 0 somewhere in the range (the intermediate value theorem). With `"unique": true`: the checker works out the slope of the formula in the unknown and a range for it on the whole box, first as a derivative and, if that fails (for example with a table), as the rise over run between any two points; if that range stays above 0 or below 0, the formula only grows or only falls, so the root is the only one in the range. If the range is too wide, the checker cuts the box in half again and again (up to `split` times, default 12, so at most 4096 pieces) and checks the sign on every piece; each piece must show the same sign. A root outside the range is not ruled out.

# Equations certificates

An `equations` certificate gives several `equations` (formulas as for `robust`, each meaning
`formula = 0`), the names of as many `unknowns`, the `parameters` with their ranges, and the
`pieces`. Unknown `i` is input `i` of the formulas; parameter `j` is input `n + j`, with `n`
unknowns. Schema: [`schemas/equations.schema.json`](../schemas/equations.schema.json);
definitions: `Englib/Core/Krawczyk.lean`, `Englib/Cert/Core/Equations.lean`.

A piece is either one box, `{"box": [[lo, hi], ...], "guess": [...], "inverse": [[...], ...]}`,
or a cut of one parameter range in two, `{"parameter": j, "at": v, "below": <piece>, "above":
<piece>}`. A box gives a range for each unknown, the program's approximate solution `guess`, and
`inverse`, an approximate inverse of the slope matrix at the guess (row `i`, column `j`: how fast
equation `i` changes with unknown `j`). None of these is trusted.

**What it proves**: for every value of the parameters in their ranges, the box of the piece that
holds those values contains exactly one solution of the equations. The checker uses the Krawczyk
test: the step `x − Y F(x)`, with `Y` the inverse, keeps every point of the box inside the box and
brings any two points closer. Then repeating the step settles on exactly one point, and that
point solves the equations. Distances are measured with each unknown in units of the width of its
range, so the units of the unknowns do not matter. A solution outside the boxes is not ruled out.

**Producing one.** The Python helper `equations_certificate` solves the equations by Newton's
method, makes the boxes, checks them, and cuts the parameter ranges of the boxes that fail.

# Fault-tree certificates

A `fault-tree` certificate gives the basic `events`, each with a range `[lo, hi]` for its
probability (over the same period), whether they are `independent`, the tree `top`
(`{"event": i}`, `{"and": [...]}`, `{"or": [...]}`, or `{"atLeast": k, "of": [...]}` for "at
least `k` of the inputs") and a `limit`. Schema:
[`schemas/fault-tree.schema.json`](../schemas/fault-tree.schema.json); definitions:
`Englib/Core/FaultTree.lean`, `Englib/Cert/Core/FaultTree.lean`.

**What it proves**: in every probability model where the basic events have probabilities in their
ranges (and are independent, if the certificate says so), the top event's probability is at most
`limit`. A gate whose inputs share no basic event uses the product rule when the events are
independent. Every other gate uses bounds that hold whatever the dependence. **What it does not
prove**: that the tree lists every way the system can fail, or that the ranges are right.

**Single points of failure.** The report always names the basic events that cause the top event
on their own, with everything else working. Add `"singleFailure": true` to claim there are none
(the *single failure criterion*). The check then refuses a tree that has some and names them:
`one failure alone causes the top event: outlet valve sticks. Fix: give each of these a backup`.

# Design-code certificates

A `design-code` certificate gives the exact reference of a law, regulation or standard (`rule`:
`issuer`, `identifier`, `edition`, `jurisdiction` as an ISO 3166 code, `"EU"` or `"none"`, and
`force`), the `inputs` with their ranges, and `checks`: each has a `name`, the `clause`, and two
formulas (written as for `robust`), `demand` and `capacity`. Schema:
[`schemas/design-code.schema.json`](../schemas/design-code.schema.json); definitions:
`Englib/Core/Compliance.lean`, `Englib/Cert/Core/DesignCode.lean`.

**What it proves**: for every value of the inputs in their ranges, every demand is at most its
capacity, so the case complies with the rule **as copied into the certificate**
(`VerifiedDesignCode.complies`). **What it does not prove**: that the copy is faithful, that the
text is in force and covers the case, or that the ranges cover the real case. Englib ships no
text of any code and writes no rule from memory: the author copies the formulas from the official
text, and a qualified person must review them. The verdict always lists this review as evidence
still needed.

# Bar-error certificates

A `bar-error` certificate gives the model `−a u'' + c u = load(x)` on `[0, L]` (`a > 0`, `c ≥ 0`,
`load` a polynomial, lowest power first), the finite element `nodes` (from 0, increasing) and
`values` (the program's solution, joined by straight lines, whose first and last values are the
fixed end values), and a bound `tol`. Schema:
[`schemas/bar-error.schema.json`](../schemas/bar-error.schema.json); definitions:
`Englib/Core/Hypercircle.lean`, `Englib/Cert/Core/BarError.lean`.

**What it proves**: every exact solution `u` (twice differentiable, with a continuous second
derivative) is within `tol` of the finite element solution at every point of the bar. The checker
builds, with exact fractions, a flux `σ` with `σ' = c u_h − load` on each element, continuous at
the nodes. Then `η² = Σ ∫ (σ − a u_h')² / a` bounds the energy of the error (Prager and Synge,
1947), and `L η² / (2a) ≤ tol²` gives the bound at every point. For plates, see
`plate-error`; for solids made of bricks, `brick-error`; for meshes of triangles, `tri-error`.

# Plate-error certificates

A `plate-error` certificate is for `−a (∂²u/∂x² + ∂²u/∂y²) + c u = f(x, y)` on a rectangle:
steady heat in a plate, a membrane under pressure, or a bar in torsion (`c = 0`); one-group
neutron diffusion with a source, a cooling fin, or a membrane on springs (`c > 0`, field `c`, 0
if left out). For a plate of several materials (fuel and reflector, steel and copper), the
optional fields `aCells`, `cCells` and `fCells` give `a`, `c` and the load cell by cell
(`aCells[i][j]` is for cell `(i, j)`); they replace `a`, `c` and `f`. Each edge is either held at
`u = g` (a polynomial, field `g`, 0 if left out) or insulated: no flow across it (list it in
`insulated`, among `"left"`, `"right"`, `"bottom"`, `"top"`). At least one edge must be held.

**Other shapes.** The plate can be any set of grid cells: an L shape, a plate with holes or
notches. `cells[i][j]` says whether cell `(i, j)` is part of the plate (all cells if left out).
Each side of a cell can be held or insulated on its own: `insulatedX[i][j]` is for the side on the
line `x = xᵢ` in row `j`, and `insulatedY[i][j]` for the side on the line `y = yⱼ` in column `i`
(`true` = insulated). These flags matter only on the boundary of the plate: an outer edge, or a
side next to a hole. So one edge can be held on one part and insulated on another. Each connected
part of the plate needs at least one held side.
It gives `a`, the load `f`, the grid lines `x` and `y`, and for each cell `(i, j)` three
polynomials in `x` and `y`: the finite element solution `uh[i][j]` and a balanced flux
`sx[i][j]`, `sy[i][j]`. A polynomial is a list of rows: row `k` holds the coefficients of
`xᵏ y⁰, xᵏ y¹, …`. Schema: [`schemas/plate-error.schema.json`](../schemas/plate-error.schema.json);
definitions: `Englib/Core/Poly2.lean`, `Englib/Core/Hypercircle2.lean`,
`Englib/Cert/Core/PlateError.lean`.

**What the checker tests**, exactly, on the cells of the plate: `uh` is continuous and equals
`g` on the held sides; in each cell `∂sx/∂x + ∂sy/∂y = c uh − f`; `sx` is continuous across
vertical sides and `sy` across horizontal ones, and the normal part of the flux is 0 on the
insulated sides; `η² = Σ ∫ ((sx − a ∂uh/∂x)² + (sy − a ∂uh/∂y)²) / a ≤ tol²`.

**What it proves**: for every exact solution `u`, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (Prager and Synge, 1947). The solution
may be given cell by cell, with the same value and the same flow `a ∂u/∂n` on both sides of
every cell side. Its slope may jump where the material changes, as long as that line is a grid
line. Its slope may also grow without limit at a corner of a cell, as long as it grows more
slowly than `1/r` (`r` is the distance to the corner). Real solutions do this at the corners of
a plate under a uniform load, at the inner corner of an L shape or a hole, where an edge
changes from held to insulated, and at the tip of a cut. Each such point must be a node of the
grid. This is not a bound at each point. A point load inside a cell is not covered. With bilinear elements, `g` must be a straight line along each
held side.

The Python producer `plate_error_certificate` builds the flux in three steps. First, one number
per cell side: how much flows across it. These are chosen close to the flow of `uh` (least
squares) so that every cell is balanced, then made exact along a spanning tree of the cells.
Second, in each cell, a flux with exactly those flows across its sides and the right divergence.
Third, the curl of a fitted biquadratic `ψ`, kept constant along each insulated stretch, brings
it closer to `a ∇uh`. The balance holds exactly whatever `ψ` is.

**A quantity of interest** (optional `goal`). An energy bound says nothing about the error at
one point in 2D. But one number from the solution often matters most: the average temperature
over a region, or the average flux in a fuel zone. Such a number is `J(u) = Σ ∫ weight · u` over
the cells. `goal` gives the `weight` (one polynomial per cell; for an average, `1 / area` on the
region's cells and `[]` elsewhere), and a solution of a second problem, the **dual** problem
`−a Δz + c z = weight`, with the same grid, materials and edges, and its held edges at 0: its
finite element solution `zh` and a balanced flux `tx`, `ty`. It also gives the claimed range
`[lo, hi]`.

The checker tests the dual problem like the first one. Then it computes, exactly,
`J_h = Σ ∫ (weight · uh + f · zh − a ∇zh · ∇uh − c zh uh)`, and checks that `J_h` lies in
`[lo, hi]` with room `m` on both sides, where `η² η*² ≤ m²` (the two energy bounds).
It proves that for every exact solution `u` and every exact dual solution `z` (both of the kind
above), `J(u)` lies in `[lo, hi]` (`Core.PlateGoal`, `Cert.VerifiedPlateGoal.within`).
It does not prove that the exact dual solution exists. The Python helper `plate_goal` adds a goal to a certificate.

# Brick-error certificates

A `brick-error` certificate is the 3D version of `plate-error`. The model is
`−a (∂²u/∂x² + ∂²u/∂y² + ∂²u/∂z²) + c u = f(x, y, z)` in a solid: steady heat in a block,
one-group neutron diffusion with a source (`c > 0`), or the pressure in a porous medium.

**The solid.** The grid planes `x`, `y` and `z` cut space into bricks. `cells[i][j][k]` says
whether brick `(i, j, k)` is part of the solid (all bricks if left out). So the solid can be an
L-shaped beam, or a block with a channel through it.

**Materials.** `a`, `c` (0 if left out) and the load `f` are the same everywhere. For several
materials (fuel and reflector, steel and copper), `aCells`, `cCells` and `fCells` give them brick
by brick; they replace `a`, `c` and `f`.

**Faces.** Each face on the boundary of the solid is either held at `u = g` (a polynomial, field
`g`, 0 if left out) or insulated: nothing flows across it. Name the insulated outer faces in
`insulated`, among `"xMin"`, `"xMax"`, `"yMin"`, `"yMax"`, `"zMin"`, `"zMax"`. Or set them face by
face: `insulatedX[i][j][k]` is for the face on the plane `x = xᵢ` at `(j, k)`; `insulatedY` and
`insulatedZ` work the same way. These flags matter only on the boundary of the solid. At least
one face must be held.

**The solution and the flux.** For each brick there are four polynomials in `x`, `y`, `z`: the
finite element solution `uh[i][j][k]` and a balanced flux `sx`, `sy`, `sz`. A polynomial is a list
over the powers of `x`. Entry `n` is a list of rows, and row `m` holds the coefficients of
`xⁿ yᵐ z⁰, xⁿ yᵐ z¹, …`. Schema:
[`schemas/brick-error.schema.json`](../schemas/brick-error.schema.json); definitions:
`Englib/Core/Poly3.lean`, `Englib/Core/Div3.lean`, `Englib/Core/Hypercircle3.lean`,
`Englib/Cert/Core/BrickError.lean`.

**What the checker tests**, exactly, on the bricks of the solid:
- `uh` is continuous, and equals `g` on the held faces;
- in each brick, `∂sx/∂x + ∂sy/∂y + ∂sz/∂z = c uh − f`;
- the normal part of the flux is the same on both sides of each inner face, and 0 on the
  insulated faces;
- `η² = Σ ∫ |σ − a ∇uh|² / a ≤ tol²`.

**What it proves**: for every exact solution `u`, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (Prager and Synge, 1947). The solution
may be given brick by brick, with the same value and the same flow `a ∂u/∂n` on both sides of
every face. So its slope may jump where the material changes, as long as that is a grid plane.
Its slope may also grow without limit along the edges and at the corners of the bricks, as long
as it grows more slowly than `1/ρ` (`ρ` is the distance to the edge or corner). Real solutions do
this along the inner edge of an L-shaped beam, at a re-entrant corner, and where a face changes
from held to insulated. This is not a bound at each point. With trilinear elements, `g` must be
bilinear on each held face (a constant or a linear `g` is fine).

The Python producer `brick_error_certificate` builds the flux in three steps:
1. One number per face: how much flows across it. These are chosen close to the flow of `uh`
   (least squares) so that every brick is balanced, then made exact along a spanning tree of
   the bricks.
2. In each brick, a flux with exactly those flows across its faces and the right divergence.
3. In each brick, fields with no divergence and no flow across the faces, fitted to bring it
   closer to `a ∇uh`.

`brick_fem` gives the finite element solution. A quantity of interest (`goal`) is not available
yet for bricks. Example: [`brick_source_block.py`](../examples/python/brick_source_block.py).

# Tri-error certificates

A `tri-error` certificate is like `plate-error`, but on a mesh of triangles, so the region can
have any outline made of straight sides. The model is `−div (a ∇u) + c u = f(x, y)`: steady heat
in a plate, one-group neutron diffusion with a source (`c > 0`), the pressure in a porous medium,
or the twist of a bar (Prandtl's stress function).

**The mesh.** `nodes` are the corner points `[x, y]`. Each entry of `triangles` gives the three
corners of a triangle, as indices into `nodes`, counterclockwise. Side `i` of a triangle goes from
its corner `i` to the next one (`0 → 1`, `1 → 2`, `2 → 0`). Two triangles that share a side must
both have its two corners, in opposite order (no corner of one triangle in the middle of a side
of another).

**Sides on the edge of the region.** Each is listed as a pair `[triangle, side]`, either in
`fixed` (`u = g` there; `g` is a polynomial, 0 if left out) or in `insulated` (nothing flows
across it). A side on the edge that is in neither list is refused. At least one side must be
fixed.

**Materials.** `a`, `c` (0 if left out) and the load `f` are the same everywhere, or are given
triangle by triangle in `aCells`, `cCells` and `fCells`.

**The solution and the flux.** For each triangle there are three polynomials in `x` and `y`: the
finite element solution `uh[k]` and a balanced flux `sx[k]`, `sy[k]`. A polynomial is a list of
rows: row `n` holds the coefficients of `xⁿ y⁰, xⁿ y¹, …`. Schema:
[`schemas/tri-error.schema.json`](../schemas/tri-error.schema.json); definitions:
`Englib/Core/DivTri.lean`, `Englib/Core/PolyTri.lean`, `Englib/Core/HypercircleTri.lean`,
`Englib/Cert/Core/TriError.lean`.

**What the checker tests**, exactly, with fractions:
- each triangle has its corners counterclockwise, `a > 0` and `c ≥ 0`;
- in each triangle, `∂sx/∂x + ∂sy/∂y = c uh − f`;
- on each shared side, `uh` is the same seen from both triangles, and so is the flow of the flux
  across it;
- on each insulated side, no flow of the flux across it; on each fixed side, `uh = g`;
- `η² = Σ ∫ |σ − a ∇uh|² / a ≤ tol²` (the integrals over triangles are computed exactly).

**What it proves**: for every solution `u` of the model, the energy of the error
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²)` is at most `tol²` (Prager and Synge, 1947). Here "solution"
has its usual meaning for this kind of equation (the *weak* form): `u` is continuous on each
triangle, its slope has finite energy, `u = g` on the fixed sides, and
`Σ ∫ (a ∇u · ∇v + c u v) = Σ ∫ f v` for every test function `v` that is 0 on the fixed sides. The
slope of `u` may jump between triangles and grow without limit near corners, as it does at the
inner corner of an L-shaped region. This is not a bound at each point.

**The mesh itself.** The checker also proves that no two triangles overlap: for each pair, it
finds a straight line with one triangle on each side (`Englib/Core/TriCover.lean`). Then the
sums over the triangles are integrals over the region they make up. It also refuses a corner
of one triangle in the middle of a side on the edge (a "hanging" corner). **Not checked:** that
this region is the right shape, that is, that it matches the drawing of the part. The checker
lists that under "evidence still needed".

**A quantity of interest** (optional `goal`). The energy bound is about the whole region. Often
one number matters most: the torsion constant of a bar, an average temperature, or the average
stress over a small area. Such a number is
`Q(u) = Σ ∫ (weight · u + weightX · ∂u/∂x + weightY · ∂u/∂y)`. `goal` gives:
- the weights, one polynomial per triangle (each list is optional; left out means 0). For an
  average over a few triangles, use `1 / area` on them and `[]` elsewhere;
- the solution of a second problem, the **dual** problem, on the same mesh with the same
  materials: its load is the weights, and it is 0 on the fixed sides. `zh` is its finite element
  solution, `sx`, `sy` its balanced flux, and `tol` its bound;
- the claimed range `[lo, hi]`.

The checker tests the dual problem like the first one (with the weights on the slope as a load:
`sx − weightX` and `sy − weightY` must balance and flow continuously). It computes the estimate
`E = Σ ∫ (weight · uh + weightX · ∂uh/∂x + weightY · ∂uh/∂y + f zh − a ∇uh · ∇zh − c uh zh)`
exactly, and checks `lo ≤ E − tol · goal.tol` and `E + tol · goal.tol ≤ hi`.
**What it proves:** for every solution `u` of the model and every solution of the dual problem,
`Q(u)` lies in `[lo, hi]` (`Englib/Core/TriGoal.lean`, `Cert.VerifiedTriGoal.within`).
It does not prove that the dual problem has a solution.

**The stress at a point.** At a sharp inner corner the true stress has no upper limit: it is
infinite at the corner point. No check can bound it there. An average over a small area near the
corner is finite, and `goal` bounds it. A real part has a rounded corner (a fillet); bounding its
peak stress needs a mesh of the fillet itself.

The Python producer `tri_error_certificate` builds the flux in three steps:
1. One number per side: how much flows across it. These are chosen close to the flow of
   `a ∇uh` (least squares) so that every triangle is balanced, then made exact along a spanning
   tree of the triangles.
2. In each triangle, the simplest field with exactly those flows (Raviart–Thomas), plus a field
   that carries the rest of the load and nothing across the sides (solved exactly).
3. In each triangle, fields with no divergence and no flow across the sides, fitted to bring it
   closer to `a ∇uh`.

`tri_fem` gives a linear finite element solution, and `tri_grid` cuts a grid of squares into
triangles. `g` may be any polynomial. Where it is not linear, the producer adds a correction to
`uh` on the triangles along the fixed side, so that `uh = g` there exactly. `tri_goal` adds a
`goal` to a certificate: it solves the dual problem, builds its flux and computes the range.
Example: [`tri_angle_torsion.py`](../examples/python/tri_angle_torsion.py). On the fine mesh,
the torsion constant `J = 2 ∫ φ` is proved to lie in [226,035, 250,087] mm⁴. The average of
`∂φ/∂y` within 5 mm of the inner corner is proved to lie in [−13.6, −6.2] (per unit of shear
modulus times rate of twist). A claim of ±5 for that average on the coarse mesh is refused.

# Mode-frequencies certificates

A `mode-frequencies` certificate gives the stiffness matrix `K` (symmetric), the mass matrix `M`,
and `modes`: claims `{"mode": k, "lo": a, "hi": b}`, "frequency number `k` lies in `[a, b)` hertz"
(number 1 is the lowest; repeated frequencies count once each). Schema:
[`schemas/mode-frequencies.schema.json`](../schemas/mode-frequencies.schema.json); definitions:
`Englib/Core/ModeCount.lean`, `Englib/Core/ModeBasis.lean`,
`Englib/Cert/Core/ModeFrequencies.lean`.

**What it proves**: the structure has a full set of modes, and in every full set at most `k − 1`
frequencies are below `a` and at least `k` are below `b`. The checker never computes a frequency.
It factors `K − σ M = L D Lᵀ` with fractions just above `a` and just below `b`, and counts the
negative entries of `D`: that count is the number of frequencies below `σ` (Sylvester's law of
inertia, proved in Lean).

**Mode shapes.** A claim can also carry `"shape"` (a computed mode shape `v`, one number per
coordinate) and `"mac"` (a number up to 1). Then the checker also needs mode `k` to be the only
mode in the range: exactly `k − 1` below `a` and exactly `k` below `b`. It computes, with
fractions, `μ = vᵀKv / vᵀMv`, the leftover `r = K v − μ M v`, and `w` with `M w = r`. It proves
that in every full set of modes, the MAC between `v` and the one mode `φ` in the range is at
least `mac`. Here MAC = `(φᵀ M v)² / (vᵀ M v · φᵀ M φ)`: it weighs each point by its mass, and 1
means the same shape. The proof: write `v` as a sum of modes. The part made of other modes is at
most `wᵀ M w / γ²`, where `γ` is how far `μ` sits inside the range (`Core.ModeShape`).

# Frequency-bands certificates

A `frequency-bands` certificate gives the stiffness matrix `K` and the mass matrix `M` (consistent
units, for example N/m and kg), optionally a frequency `above` (hertz), and `bands` `[low, high]`
(hertz). Schema: [`schemas/frequency-bands.schema.json`](../schemas/frequency-bands.schema.json);
definitions: `Englib/Core/Modes.lean`, `Englib/Cert/Core/Modes.lean`.

**What it proves**: every mode `K φ = λ M φ` (with `φ ≠ 0` and `λ ≥ 0`) has its frequency
`√λ / 2π` above `above` and in none of the bands. The checker never computes a frequency. For a
band `[a, b]` of `λ` values it builds `B = K Z K − (a + b) K + a b M`, with `Z` the exact inverse of
`M`. In every mode, `φᵀ B φ = (λ − a)(λ − b) φᵀ M φ`, so if `B` and `M` are positive definite (shown
by an exact `LDLᵀ` factorisation), no mode has `λ` in `[a, b]`. `π` is bounded by
`3.141592 < π < 3.141593`, and the bands are widened by these bounds. Damping is not included.

# Bill certificates

A certificate of kind `bill` gives `quantity` and `price` (largest values, one per item) and
`budget`. Schema: [`schemas/bill.schema.json`](../schemas/bill.schema.json); definitions:
`Englib/Building/Quantities.lean`, `Englib/Cert/Building/Quantities.lean`.

**What it proves**: a bill of quantities stays within a budget, for any quantities and prices up to the largest ones.

# Water certificates

A certificate of kind `water` gives `phase` (`"liquid"` or `"steam"`), `pressure` (MPa),
`temperature` (K), `enthalpy` (kJ/kg), `volume` (m³/kg) and a relative `tolerance`.
Schema: [`schemas/water.schema.json`](../schemas/water.schema.json); definitions:
`Englib/Core/Water.lean`, `Englib/Cert/Core/Water.lean`.

**What it proves**: the point is in region 1 (liquid) or region 2 (steam) of IAPWS-IF97, and the
two values agree with the formulas of the release within the tolerance. Points of regions 3 and 5,
or too close to boiling, are refused.

# Boiler and turbine certificates

A `boiler` certificate gives `feedPressure`, `feedTemperature`, `steamPressure`,
`steamTemperature` (MPa, K), `flow` (kg/s), `heat` (kW) and a relative `tolerance`. A `turbine`
certificate gives `inPressure`, `inTemperature`, `outPressure`, `outTemperature`, `flow`, `power`
and `tolerance`. Schemas: [`schemas/boiler.schema.json`](../schemas/boiler.schema.json),
[`schemas/turbine.schema.json`](../schemas/turbine.schema.json); definitions:
`Englib/Core/SteamBalance.lean`, `Englib/Cert/Core/SteamBalance.lean`.

**What it proves**: the water states are in range (liquid feed water in region 1, steam in region 2
of IAPWS-IF97), and flow times enthalpy difference is within the tolerance of the heat or power.
A `turbine` must also pass the **second law**: the entropy of the steam may not fall (Englib
bounds it exactly; see `Core.SteamEntropy`). Wet steam is handled by `wet-turbine`. Heat losses
are not modelled.

# Wet steam certificates

A `wet-steam` certificate gives `temperature` (K), `dryness` (share of steam by mass, 0 to 1),
`enthalpy` (kJ/kg) and an absolute `tolerance` (kJ/kg). A `wet-turbine` certificate gives
`inPressure`, `inTemperature`, `outTemperature`, `outDryness`, `flow`, `power` and a relative
`tolerance`. Schemas: [`schemas/wet-steam.schema.json`](../schemas/wet-steam.schema.json),
[`schemas/wet-turbine.schema.json`](../schemas/wet-turbine.schema.json); definitions:
`Englib/Core/WetSteam.lean`, `Englib/Core/SteamBalance.lean`, and their `Cert` files.

**What it proves**: the enthalpy (or the power) agrees with IAPWS-IF97 within the tolerance. The
saturation pressure is not a rational number; it is bounded between two rationals, and a proved
Lipschitz bound turns that into exact bounds of the enthalpy (about 10⁻¹² kJ/kg wide). Covered from
273.15 K to 623.15 K. A `wet-turbine` must also pass the second law: the entropy of the steam
may not fall.

# Steam generator certificates

A `steam-generator` certificate gives `flow` (heat capacity flow), `conductance`, `hot`,
`saturation` and `needed` (heat), in consistent units, with `tests` (a list of lists of named
parameters) and `conditions` (other parameters of the use). Schema:
[`schemas/steam-generator.schema.json`](../schemas/steam-generator.schema.json); definitions:
`Englib/Resources/Nuclear/SteamGenerator.lean`,
`Englib/Cert/Resources/Nuclear/SteamGenerator.lean`.

**Range.** `flow`, `conductance`, `hot` and `saturation` are compared with the tests using the
values of the calculation; `conditions` may add parameters but not replace these. Every
test must therefore record them. Outside the tests: refused.

**What it proves** (`VerifiedSteamGenerator.le_heat`): the heat of the model is at least
`needed`. That the model is right in the tested range is evidence.

# Containment certificates

A `containment` certificate gives, in SI units, `volume`, `airPressure` and `design`
(absolute), `airTemperature` and `temperature` (K), `steamConstant`, `steam` (kg), with `tests`
and `conditions` as above. Schema:
[`schemas/containment.schema.json`](../schemas/containment.schema.json); definitions:
`Englib/Resources/Nuclear/Containment.lean`,
`Englib/Cert/Resources/Nuclear/Containment.lean`.

**Range.** `volume` and `steam` are always compared with the tests; the temperature only if the
tests record it, as a condition.

**What it proves** (`VerifiedContainment.real_le_design`): the real pressure is within the
design one, if evidence shows that in range the model does not underestimate it.

# Pressure equipment certificates

`nuclear-steel`: `country`, `law`, `elongation` (fraction), `impact` (J), `strength` (MPa).
`main-circuit`: `country`, `law`, `design`, `allowed`, `reached2`, `reached3`,
`reached3Degraded` and `test` (pressures above atmosphere, same unit), `years`, `flaws`
(load factors). Schemas: [`schemas/nuclear-steel.schema.json`](../schemas/nuclear-steel.schema.json),
[`schemas/main-circuit.schema.json`](../schemas/main-circuit.schema.json); definitions:
`Englib/Resources/Nuclear/PressureEquipment.lean`,
`Englib/Cert/Resources/Nuclear/PressureEquipment.lean`.

Transcribed so far: `FR`, `arrete-2015-12-30-n1-ferritic-v1` and `arrete-1999-11-10-v1`. The scope
of these rules, the measurements, inspections and other duties remain evidence.

# Worker dose certificates

A `worker-dose` certificate gives the monthly doses of a worker and claims
that they respect a regulation. The country is a parameter; only France is
transcribed so far (Code du travail, R. 4451-6 to R. 4451-8). Schema:
[`schemas/worker-dose.schema.json`](../schemas/worker-dose.schema.json);
authoritative definitions: `Englib/Resources/Nuclear/DoseLimits.lean`,
`Englib/Cert/Resources/Nuclear/WorkerDose.lean`.

| Field | Type | Meaning |
|---|---|---|
| `country` | ISO 3166-1 two-letter code, e.g. `"FR"` | country of the regulation |
| `law` | `"code-travail-dose-v1"` | named, versioned regulation of that country |
| `reading` | `"calendar-months"` or `"any-day"` | when a period of consecutive months may start |
| `group` | `"adult"` or `"young"` | eighteen or more; sixteen or seventeen |
| `wholeBody`, `skin`, `extremities`, `lens` | rationals, same length | mSv per month, oldest first; `skin` is the most exposed 1 cm² |
| `unborn` | rational | optional: mSv from the declaration of pregnancy to birth |

**What it proves** (`VerifiedWorkerDose.compliesGiven`): every worker whose
real doses are bounded by these totals complies with the transcribed articles.
With `unborn`, one duty remains to be shown by evidence: keeping that dose as
low as reasonably possible.

**Limits.** The French text does not say on which day the twelve months may start. With
`any-day`, thirteen months are checked against the limit: a refusal does not
prove a breach. Doses before the first month are not counted. Emergencies,
radon, zones, classification and the public are not covered. Not reviewed by a
lawyer or a radiation protection expert.

**Error messages**: shape errors, `negative dose`, unknown `country`, `law`, `reading` or
`group`, `R. 4451-6: wholeBody exceeds 20 mSv over …`, `R. 4451-7: unborn must
be below 1 mSv`.

# Cash-flow certificates

A `cash-flow` certificate states rational cash flows (end of periods
`0, 1, …`), and optionally a discount rate and an IRR bracket. Schema:
[`schemas/cash-flow.schema.json`](../schemas/cash-flow.schema.json);
authoritative definitions: `Englib/Finance/DiscountedCashFlow.lean`,
`Englib/Cert/Finance/CashFlow.lean`.

| Field | Type | Meaning |
|---|---|---|
| `cashflows` | rationals | `c 0` (today), `c 1`, … |
| `discountRate` | rational `r > −1` | optional; the checker reports `NPV(r)` exactly |
| `irrBracket` | `[lo, hi]` | optional; checked: `−1 < lo < hi`, `NPV(lo) > 0 > NPV(hi)` |

**What it proves**: an IRR lies in `(lo, hi)` (`VerifiedCashFlow.irr_exists`,
intermediate value theorem over `ℝ`). If the cash flows are conventional (an
outlay, then non-negative cash flows, reported by the checker), the IRR is
unique (`irr_unique`) and every discount rate in `(−1, lo]` gives a positive
NPV (`npv_pos_of_le_lo`). With several sign changes, only existence is
claimed.

**Limits.** End-of-period cash flows, a constant rate, no taxes, inflation or
uncertainty.

**Error messages**: `discountRate must be > -1`, `irrBracket: need -1 < lo < hi`,
`irrBracket: NPV(lo) = … is not > 0`, `irrBracket: NPV(hi) = … is not < 0`.

## The report

`englib-check --report FILE...` prints one JSON line per certificate, as `--json` does, with
these fields added, so that a record of the check (for example a signed one) names exactly what
was checked and by what:

| Field | Meaning |
|---|---|
| `sha256` | the SHA-256 digest of the file's bytes (FIPS 180-4), 64 hexadecimal digits |
| `englib` | the version of Englib (from `lakefile.toml`) |
| `commit` | the environment variable `ENGLIB_COMMIT`: `scripts/englib-check` sets it to the git commit of the checkout, followed by `-modified` when the Lean sources differ from it; the container image holds the commit it was built from; `null` when unknown |
| `lean` | the Lean version |
| `verifier` | the Lean function that checked the certificate, for example `Englib.Cert.verifyDTSOSJson` |
| `guarantee` | the type that function returns on success, for example `Englib.Cert.VerifiedDTSOS`: its proof fields are the theorems the verdict rests on |

The digest identifies the file; it is not part of any proof. `verifier` and `guarantee` come from
a table generated by `scripts/schemas.py` (`Englib/Cert/Fields.lean`), and `Tests/CheckerReport.lean`
checks that each function exists and returns that type.

## Versioning

Breaking changes to the formats will bump the minor version (pre-1.0) and add
a `"format"` field; current certificates have none. Equilibrium certificates
written for v0.1 (no `kind` field) remain valid.
