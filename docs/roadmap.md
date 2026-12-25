# Roadmap

## v0.1 (done)
- Core: dimensions/quantities, positivity refinements, finite graphs with a
  sound connectivity checker.
- Control: LTI state space (discrete + continuous predicate), superposition,
  invariant sets, Lyapunov / ranking-function lemmas, quadratic Lyapunov
  test, series / parallel / output-feedback realisations with correctness
  proofs.
- Civil: non-degenerate meshes, supports, force-density nodal equilibrium,
  global force and moment balance.
- Cert: JSON truss certificates, proof-carrying `VerifiedTruss`, CLI.

## v0.2 (released 2026-12-01)
- Civil: equilibrium matrix `A` and statics matrix `[A | E]`, principle of
  virtual work (external work = internal work), **Maxwell's rule proved
  necessary** (`maxwellCount_of_loadCarrying`) and mechanism detection from a
  failed count (`exists_unbalanced_load`). Module `Civil.Truss.Statics`.
- Civil: **stability and determinacy certificates** (`Civil.Truss.Determinacy`,
  `Cert.Civil.Truss.Stability`): a right inverse of `[A | E]` proves the truss carries
  every load, a two-sided inverse proves static determinacy (and
  `m + r = d n`), a mechanism mode proves some load cannot be carried. JSON
  kind `truss-stability`, Python producer, corpus, CLI verdicts.
- Civil: **completeness** (Fredholm alternative): over a field exactly one of
  the two certificates exists; determinate ⇔ carries every load ∧
  `m + r = d n`. Checker about 3× faster (cached `S`, one product).
- Control: **exact Lyapunov certificates** for `x[k+1] = A x[k]`
  (`Core.Dynamics.Lyapunov.Discrete`, `Cert.Core.Dynamics.Lyapunov`, kind `dlti-lyapunov`): exponential
  decay, transient bounds, convergence to 0; Python producer and corpus.
- Tooling: GitHub Actions (build, tests, axiom audit of every declaration,
  all language examples, notebook, paper; weekly benchmarks).
- Civil: **sparse** stability checking (`mul_eq_sum_support`): a 162-DOF
  truss is checked in 2.1 s instead of 14.1 s (GitHub-hosted runner).
- Examples: stability and Lyapunov certificate producers in **C++, Java and
  Rust** (content-identical to the Python producer).
- Energy: **water distribution networks** (`Core.FlowNetwork`,
  `Civil.Hydraulic.PipeNetwork`, kind `pipe-network`): exact continuity,
  energy within an explicit tolerance, mass and power balance (Tellegen).
- Control: **continuous-time Lyapunov certificates** (`Core.Dynamics.Lyapunov.Continuous`,
  kind `ctlti-lyapunov`): checked over `ℚ`, transported to `ℝ`; exponential
  decay `V(x(t)) ≤ e^{−2αt} V(x(0))`, transient bounds and convergence for
  every real solution of `ẋ = A x`; Python producer, corpus, schema.
- Control: **controllability and observability** (`Core.Dynamics.Controllability`, kind
  `controllability`): the inputs reach any state, or the sensors give the starting state; a
  refusal names what can never be changed or seen. Full rank is checked modulo a prime.
- Organisation: library reorganised by discipline (`Civil/Truss`,
  `Cert/Truss`, `Cert/Control`, `Control/Lyapunov`), Mathlib-style module
  docstrings, generated import file, `docs/organization.md`.
- Civil: **assembly-sequence certificates** (`Civil.Truss.Assembly`), a first
  step towards Laman's theorem: Henneberg type-I constructions from the
  ground or relative to the rigid motions prove the absence of mechanisms
  with certificates linear in the truss size (method of joints in reverse).

## v0.3 (released 2026-12-01)
- Layout until 0.5.0: `Core` plus one folder per OECD FORD field (`Civil` 2.1,
  `Electrical` 2.2, `Mechanical` 2.3, `Economics` 5.2), layering checked in
  CI (`scripts/check_layers.py`); see [organization.md](organization.md).
- Civil: **member strength and Euler buckling checks** (done:
  `Civil.Truss.Strength`, kind `truss-design`); next: inelastic buckling
  curves and design-code partial factors as explicit, documented options.
- Energy: DC power flow on `Core.FlowNetwork` (done: `Electrical.Power.DCPowerFlow`,
  kind `dc-power-flow`), N−1 security for line and generator outages with
  redispatch (done); next: AC power flow.
- Mechanics: rigid-body statics with tolerances (done:
  `Mechanical.Statics.Wrench`, kind `static-equilibrium`) and two-sided period
  bounds (done).
- Economics: NPV/IRR certificates (done: `Finance.DiscountedCashFlow`,
  kind `cash-flow`).
- Packaging: `englib-cert` Python package and a reusable GitHub Action
  (done).
- Mechanics: first module (done: `Mechanical.Vibration.Linear`, energy
  balance and natural-frequency certificates, kind `vibration-frequency`);
  forced harmonic response with amplitude bounds (done:
  `Mechanical.Vibration.Forced`, kind `forced-vibration`) and decay rates of
  free vibrations (done: `Mechanical.Vibration.Decay`, kind `vibration-decay`);
  next: strength of materials (beams).
- Community starter issues: continuous-time Lyapunov producers in C++/Java/
  Rust, LMI notebook,
  minimum service pressure in pipe networks, bibliography verification.

## Priorities from the state-of-the-art survey

See [state-of-the-art.md](state-of-the-art.md) §9. In short:

1. **Civil (unoccupied territory, highest novelty):** equilibrium matrix and
   rank, Maxwell's rule proved necessary, Laman's theorem (Henneberg moves),
   static-determinacy certificates, LP-based limit analysis (building on Lean
   LP duality).
2. **Control:** exact Lyapunov/LMI certificate checker over ℚ (LDLᵀ), reusing
   ideas from `leanprover/sos`; align definitions with Doll & Shames'
   control library rather than duplicating general stability theory.
3. **Units:** `Core.Units` now uses Physlib dimensions (done); work towards a shared Lean units library
   with Bobbin et al., `lean-units` and Physlib.
4. **Certificates:** follow the VIPR recipe (versioned format, corpus,
   reference + verified checker); cascaded continued-fraction rationalisation
   (as in vorc) in the Python helper.

## v0.4 (in progress)
- Every engineering group has a first module (done); next: the empty fields of
  [classification.md](classification.md), and JSON
  certificate kinds for the new fields where a producer would emit data
  (stoichiometry, treatment trains, chemostat design), and deeper content
  in 2.4 (reactor balances) and 2.7 (mass balances of water bodies).

## Checks across the life of a project

A project is checked at every stage, from the first requirements to the scrapyard. Below: the
checks Englib can make exact (proved, or computed exactly and recomputed), what already exists,
and what to add. Most useful first.

**Already there:**
- the limits of physics: conservation of mass, energy and flow, heat-cycle bounds;
- margins and sensitivity: `robust` (proved over whole input ranges), and advice on 25 kinds;
- worst-case combinations: `robust` checks every corner of the input box, `combinations` checks
  load combinations;
- tolerances: `tolerance`, `dimension-chain`, `divider`;
- standards: `Core.Compliance`, `design-code`;
- single failures and fault trees: `Core.Reliability.Redundancy`, `fault-tree`;
- catalogs of real parts: `Core.Catalog`, resistor values;
- choosing between options: `Practice.Pareto` (the best for given weights is never beaten on
  every criterion).

**To add:**
1. **Budgets** (done: `budget`). Mass, power, heat, data rate, delay and cost add up over the parts of a system.
   Check that each subsystem stays within its share and that the shares fit the total, at
   every level of a tree of subsystems. Advice: which part uses the most, and the room left.
2. **Requirements traced to evidence** (done: `requirements`). Each requirement points to the parts that meet it and
   to its proof: an Englib certificate, a test, an inspection. Check that none is left
   without evidence, that each certificate passes, and list what is still missing.
3. **Failure modes (FMEA)** (done: `fmea`). A table of how each part can fail, how bad that is and how likely.
   Check that every part has its modes, and that every mode above a set level has an action.
   The levels come from the standard followed (a parameter).
4. **Single points of failure** (done: fault trees, `"singleFailure"`; networks, `single-points`). In a fault tree or a network, find every part whose failure
   alone stops the system (a cut of size one), and name it.
5. **Faults that spread** (done: `fault-spread`). In a graph of what affects what, check that no fault can reach a
   hazard without crossing a barrier, and name the path when one can.
6. **Derating and part status** (done: `derating`, with ratings read from the parts catalog). Catalog parts carry their ratings and a derating rule
   (for example "use at most 50% of the rated power"), and their status (in production,
   end of life). A design that loads a part past its derated rating fails; strict mode
   refuses end-of-life parts.
7. **Second sources** (done for catalog parts in `derating`). For each catalog part, find other catalog parts that pass the same
   checks, so a part that is no longer made can be replaced.
8. **Operating envelope** (done: `operating-range`). Every part's rated range (temperature, humidity, altitude,
   vibration, radiation) must cover the environment the system will see. Name the part and
   the limit that is too narrow.
9. **Interfaces** (done: `fit`, hole and shaft fits; `logic-levels`; `mix-ups`, connectors that cannot be swapped or plugged the wrong way). Two sides of an interface must match: shaft and hole fits (ISO 286),
   voltage levels, pin assignments, connectors that cannot be plugged the wrong way.
10. **Drift and ageing** (done: `drift` in `robust`). Widen each input's range by its drift over the service life, then
    rerun the margin checks: a design that passes only when new is flagged.
11. **Testability** (done: `testability`, with a proof that every two faults are told apart).
    From a table of which test sees which fault, check that every fault is
    seen by some test, and list the ones that are not.
12. **Calibration** (done: `uncertainty-budget`, `calibration-chain`). Carry the uncertainty of each instrument through a calibration chain,
    and check the final uncertainty against the requirement.
13. **Maintenance and spares** (done: `spares`, `availability`). From failure rates and service intervals, check that the
    system stays available enough and that the stock of spares covers the period.
14. **End of life** (done: `radioactive-decay`, which also checks decay heat and pollutants;
    `end-of-life`, the share of a product reused or recycled; `recycling`, waste streams). Time for activity, decay heat or a pollutant to fall below a limit
    (nuclear first); shares of material recycled.
15. **Ease of building, mounting and unmounting** (done: `tools`, a toolkit turns every
    fastener), with the tools, procedures and machines that exist (catalogs of tools and
    machines, like the catalogs of parts):
    - *tool access* (done: `tool-room`, room for a socket or key straight above each bolt;
      `spanner-swing`, room to swing an open-end spanner): around each fastener, room for a standard tool
      (the spanner or socket for an M10 nut, its swing angle), checked like a clash between
      solids;
    - *assembly order* (done: `assembly`): an order exists in which every part can be put in place, and for
      maintenance, the list of parts to remove to reach a given part, shortest first;
    - *machines and processes* (done: `machines`, `lifts`): each part is within what a named
      machine or process can do (size, bend radius, hole size, tolerance grade), and each lift
      within the crane's capacity at its reach;
    - *mistake-proofing* (done: `mix-ups`): parts that look alike cannot be mounted the wrong
      way or swapped.
16. **Trade-offs** (done: `trade-off`). Among listed options, prove that the chosen one is not beaten on every
    criterion at once by another option.

**Not for Englib** (they need people, not proofs): gathering what users want, judging if the
finished system solves the real problem, security against tampering, installation procedures,
and why a trade-off was chosen. Englib can still hold the result of these as evidence.

## Next
- **Compliance** (`Core.Compliance`, done: foundation; first Eurocode clauses in
  `Civil.Steel.EN1993Compression`, not yet independently reviewed): more clauses,
  national annexes from their official texts, the 2022 edition;
  certificates that name the rule and list the evidence they rely on (done: `design-code`).
- **Waiting for review** (copies of rules that a qualified person must check against the
  official text):
  - `examples/python/design_code_gas_pipe.py`: 49 CFR 192.105, 192.111, 192.113 and 192.115
    (United States), copied from the Cornell LII text on 2026-12-06, because the official eCFR
    could not be read that day.
- **Explicit laws**: design checks name their law and version (done); head-loss laws of pipe
  networks, quadratic and Hazen–Williams (done: `HeadLossLaw`); the N−1 criterion (done:
  `dc-power-flow`); next: more member laws (a design code only with its edition and clause).
- **Graph** (done): the connectivity checker is complete, so `Connected` is
  decidable.
- **Civil**:
  - Laman's theorem in 2D: Henneberg type-II moves, then the generic
    characterisation (type-I sequences are done, `Civil.Truss.Assembly`); a type-II step at
    given coordinates depends on the flexes of the whole truss before it, so its certificate
    needs more than the new node;
  - member forces from force densities given lengths (over `ℝ`, `√`);
  - stress / buckling checks via `Core.Bounds` and `Core.Units`;
  - beams and frames (done: `Civil.Beam`, `Civil.Frame`, space frames `Civil.Frame.Space`,
    virtual work and the static theorem for plane frames `Civil.Frame.Plastic`, kind
    `frame-collapse`); next: other loads and supports, elastic state of frames, the static
    theorem for space frames.
- **Control**:
  - switched and delayed systems are done: fixed delays of any length, jitter through a
    common certificate, bounded disturbances and per-state bounds `xᵢ² ≤ (P⁻¹)ᵢᵢ V(x)`, dwell
    time and average dwell time, dwell time with disturbances, invariant ellipsoids for
    switched systems with disturbances, and a dependency-free search for common Lyapunov
    matrices;
  - nonlinear layer: done for the first round (bounded uncertain parameters,
    `Core.Dynamics.Lyapunov.Polytopic`, `parameter_corners`; the circle criterion in
    discrete and continuous time, `dlti-sector`, `ctlti-sector`; the Popov criterion,
    `ctlti-popov`; polynomial Lyapunov functions by sums of squares, `sos-lyapunov`; regions
    of attraction, `sos-region`; polynomial maps, `dt-sos-lyapunov`). Next: rational and
    non-polynomial nonlinearities (a pendulum's sine, by bounds), and a faster search;
  - invariant ellipsoids: a proof that a region is the largest (invariant ellipsoids with
    limits on commands and states under bounded disturbances, a whole box of starting states
    and the largest box found by an LMI search in pure Python, in discrete and continuous time,
    `H∞`, `H₂`, passivity and stability certificates, are done);
- **Cert**:
  - code generator: `cert.json → Generated/Design.lean` with a
    `decide +kernel` theorem, for kernel-level checking in CI;
  - certificates for control (Lyapunov matrices, invariant polytopes);
  - floating-point numbers in certificates (done: a JSON number is read as the exact decimal
    it writes, and `"n/d"` strings are accepted, in every kind; arrays in a file beside the
    certificate, `.npy` or raw little-endian, bound by their SHA-256 and read exactly, in every
    kind: `Cert.Arrays`). Next: hand the parsed tree to the handlers, so that an array from a
    file is not printed and parsed again (it costs about twice the CPU time of the same array
    in JSON today); measure dyadic or scaled-integer arithmetic against `Rat` in the kinds that
    read float data. Not planned: HDF5 or VTK in the checker (converters belong to the
    producers).
- **Proofs about rounding** (research). Engineering software computes in floating point, and
  what it computes is the result that matters. Today the checker reads the numbers a program
  wrote exactly, and a few kinds bound the error of a float answer a posteriori
  (`linear-system`, `sparse-system`) or follow rounding through a network
  (`relu-float-bounds`, on an error model `|fl(x) − x| ≤ u|x| + η`). Next:
  1. the binary formats of IEEE 754 defined in Lean (values, rounding to nearest even,
     overflow, subnormals), with the error model proved from them instead of assumed (done
     2026-12-22: `Englib.Core.Float`, rounding to nearest as an exact function on fractions,
     proved to give the nearest number of the format, `|fl(x) − x| ≤ u|x| + η` and no overflow
     below the largest finite number; `relu-float-bounds` now rests on it; 2026-12-23: the
     directed roundings toward `+∞`, `−∞` and `0`, with twice the error bound, `Float.Dir`,
     `float-error-bound` field `rounding`; the definitions checked against the text of the
     standard, clauses 3.3, 3.6, 4.3, 5.1, 5.4.1, 7.4 and 7.5; `binary128`, the extended format
     of `binary64` (x87), an intermediate format with double rounding (`Fmt.twice`) and
     flushing subnormal numbers to zero (`Fmt.flush`), fields `intermediate` and `subnormals`);
  2. error bounds of the common algorithms, proved once: sums and dot products in any order,
     Horner's rule, triangular solves, LU and Cholesky factorizations (bounds on the backward
     error), with or without fused multiply-add (sums in any order, dot products, Horner's rule
     and the residual of each step of a triangular solve done 2026-12-22:
     `Englib.Core.Float.Error`, the model shared with `relu-float-bounds`; whole triangular
     systems, LU and `L D Lᵀ` done 2026-12-23, forward error bounds against the exact solution,
     through straight-line programs whose operands carry errors, `Float.slpRun_spec`; Cholesky's
     method with its square roots, whose exact factors are not fractions, against a reference
     in fractions, `Float.cholErrUp_spec`);
  3. kinds whose claim is about the float computation itself: the result a given algorithm
     computes in a given format, on the inputs of the certificate, is within a proved bound of
     the exact one, without recomputing it exactly. Each item cites the edition and clauses of
     the standard it relies on. Done 2026-12-22: `float-error-bound` (sums, dot products,
     Horner's rule; 2026-12-23: triangular solves, LU, `L D Lᵀ`, and linear loops
     `x_{t+1} = A x_t + B u_t` for any bounded inputs, over a horizon or at every step when the
     loop contracts in the largest row sum of `|A|`, or over `N` steps, by the powers `Aᵖ`:
     an oscillator, a lightly damped closed loop; `error-accumulation`, errors carried by any
     repeated computation `x_{k+1} = f(x_k)` that amplifies an earlier error by at most `L` and
     adds at most `δ` at each step; formulas of `+ − × ÷ √` and fused multiply-adds on given
     inputs, `algorithm: "formula"`, with the steps a rounding leaves exact detected, so that
     Kahan's formula for the area of a needle-like triangle gets a bound nine orders of magnitude
     below Heron's);
  4. next, from the literature on IEEE 754: compensated summation (Kahan's summation and the
     exact error of an addition, `TwoSum`; the augmented operations of IEEE
     754-2019, clause 9.5), whose bound needs the exactness of the format and not only its error
     model; the tighter model `u / (1 + u)` of rounding to nearest; reproducible sums (the same
     result whatever the order or the number of processors); decimal formats (clause 3.5), for
     money and metrology; elementary functions with a stated accuracy (`exp`, `sin`, ... are not
     correctly rounded in most libraries: a claim needs the library's documented error bound).
- **Known engineering pitfalls.** Checks for failures that are well known and still frequent,
  each a proved claim about the design as given, with the conditions of the claim stated:
  - integral windup: an integral controller whose actuator saturates keeps integrating, then
    overshoots. A check that, with the saturation and the anti-windup scheme of the design
    (clamping, back-calculation, conditional integration), the integrator state and the
    overshoot stay within bounds for every reference step and disturbance in given ranges
    (Englib has `pid` and invariant ellipsoids with limits on commands, without windup);
  - noise sensitivity of derivatives: a finite difference amplifies the noise of its samples
    by about `1 / h` (and a filtered derivative by its high-frequency gain). A check that the
    derivative of a signal with noise of a given bound, step `h` and filter, has an error
    below a tolerance, and the step that minimises truncation plus noise;
  - nested feedback loops (acceleration or current inside velocity inside position, flow
    inside level, temperature inside pressure): each inner loop must be fast enough that the
    outer one sees it as nearly ideal, or the loops interfere (oscillation, overshoot, loss of
    stability). Two checks: the usual design rule, a ratio of bandwidths between successive
    loops at least a factor given with its source; and, better, a proof on the whole cascade
    rather than on each loop alone: stability and margins of the complete closed loop (with
    the Lyapunov, small-gain and invariant-ellipsoid checks, on the model with every loop),
    and a bound on how far the outer loop's response departs from its design with an ideal
    inner loop, so that the separation is shown, not assumed. The same for loops sharing an
    actuator or a plant (interaction between loops of a multivariable process);
  - fan-in and fan-out of logic circuits: the count of inputs a net feeds is checked
    (`logic-schematic`, `maxFanout`) and the static levels and currents (`logic-levels`).
    Next: fan-in limits, and the timing effect of fan-out (each input adds capacitance, so
    rise times and delays grow), against data-sheet values with their family and edition;
  - more of the same kind, each with its source: resonance of a structure or shaft near a
    forcing frequency, water hammer on valve closure, buckling of thin parts under
    compression, aliasing when a signal is sampled below twice its bandwidth, ground loops,
    thermal runaway of transistors, fatigue at notches, cavitation at pump inlets, integer
    overflow in counters and timers (partly `fixed-point-controller`).
- **Piping systems and hydraulic circuits, checked as a whole.** Englib checks parts: a network
  state (`pipe-network`), the head loss of a pipe (`pipe-loss`), a pump's flow, suction head
  and motor (`pump`), heat lost by an insulated pipe (`pipe-insulation`), flow meters
  (`venturi-flow`) and the flows of a P&ID (`flow-network-balance`). Next, one certificate for
  a whole circuit (water, heating, cooling, process, fire protection), each item with its law,
  version and source:
  - pressure everywhere within the ratings of pipes, fittings and valves, and above the vapour
    pressure with a margin, so that no point cavitates (pump inlets, valves, high points,
    orifices);
  - pressure drops along every path, and the pump at an operating point on its curve that
    delivers the head and flow required, with the available suction head above the required
    one (NPSH) at every operating point, including several pumps in parallel or series;
  - water hammer: the surge from the fastest valve closure or a pump trip (the Joukowsky rise
    for a closure faster than the pipe's reflection time, a slower closure otherwise) within
    the ratings, and the closure time that keeps it there;
  - expansion tanks and pressure relief: a tank that absorbs the thermal expansion of the
    water between the filling and the highest temperature while keeping the pressure between
    its limits; relief valves sized for the worst case;
  - valves: control valves with authority and range for their flows, check valves where flow
    must not reverse, isolation for maintenance;
  - condensation and heat: surfaces of cold pipes above the dew point of the air or insulated
    enough (with `pipe-insulation`), freezing of exposed pipes, condensate drainage of steam
    lines, thermal expansion of pipes taken up by loops or joints;
  - velocities within limits (noise and erosion above, deposits below), air vents at high
    points, drainage at low points.
- **Chimneys and flue systems, checked as a whole.** Englib checks the air for combustion
  (`combustion-air`), the flame temperature (`flame-temperature`), the ground concentration of
  a plume from a given effective height (`plume-ground`) and vortex shedding of slender
  structures (`FluidThermal.Fluid.VortexShedding`). Next, one certificate for a chimney
  and its appliance (domestic, boiler house, industrial stack), each item with its law,
  version and source:
  - draught: the stack effect `(ρ_air − ρ_flue) g H` from the temperatures of the flue gas and
    of the outside air, at least the losses of the flue (friction, fittings, the cap) and the
    draught the appliance needs, at the worst outside temperature and the lowest firing rate;
  - the flue gas: its flow and density from the fuel, the excess air and the temperature (with
    `combustion-air`), its cooling along the flue (with the insulation of the wall), and its
    velocity within limits;
  - condensation: the inner wall above the dew point of the flue gas (water, and the acid dew
    point with sulphur), or a liner and drainage made for condensing appliances; no freezing
    of condensate at the top;
  - temperatures: the outer wall and nearby combustible materials below their limits in
    normal use and in a chimney fire, with the clearances given;
  - height and outlet: above the roof and nearby buildings so that the wind does not push the
    gas back down, and high enough for the plume to disperse (with `plume-ground`);
  - pressure: a flue under positive pressure tight to that pressure, no spillage into rooms;
    enough air supplied to the room for the appliance and the draught;
  - structure: tall stacks under wind (with vortex shedding and its dampers), earthquake and
    their own weight; thermal expansion of liners.
- **Resonance in coupled systems.** Englib checks the natural frequencies of one structure
  (`mode-frequencies`, `vibration-frequency`, `cantilever-frequency`), the steady response to a
  harmonic load (`forced-vibration`), the decay of free vibration (`vibration-decay`), modal
  combination (`modal-combination`) and vortex shedding of a cylinder (`vortex-shedding`).
  Next, checks for systems whose parts exchange energy, with the claim on the coupled system:
  - frequency separation: every natural frequency of the coupled system (structure and
    machine, floor and equipment, piping and pump, shaft and casing, vehicle and track)
    outside bands around every forcing frequency of the operating range, with the margin
    given; a Campbell diagram for rotating machines (critical speeds and their crossings
    with running speeds and their multiples);
  - energy transfer between nearly equal modes (beating), and absorbers: tuned mass dampers
    whose frequency and damping keep the response below a limit over a range of the main
    structure's frequency (the uncertainty of the tuning);
  - parametric and self-excited vibration: a stiffness or a load that varies periodically
    (Mathieu stability regions), stick-slip, shaft whirl, and feedback through a controller
    (with the control checks: a loop must not excite a structural mode);
  - acoustic and fluid coupling: piping pulsations from pumps and compressors against the
    acoustic modes of the lines, sloshing in tanks, flow-induced vibration of tube bundles;
  - human-induced vibration: footbridges and floors whose frequencies avoid walking and
    running, or whose accelerations stay within comfort limits for the loads given.
- **Bridges and wind.** Aeroelastic checks on a bridge deck, a cable or a tall slender
  structure, each with its law, version and source:
  - vortex-induced vibration of the deck and of cables (with `vortex-shedding`), with the
    amplitude at lock-in within limits;
  - flutter: the critical wind speed above the design wind speed with a margin, from the
    flutter derivatives of the section (measured in a wind tunnel; the derivatives are inputs
    with their source) and the frequencies of the bending and torsion modes;
  - galloping (the Den Hartog criterion for the section's aerodynamic coefficients) and
    torsional divergence;
  - buffeting: the response to turbulent wind within limits of stress and comfort;
  - rain–wind and wake-induced vibration of stay cables, and the damping that suppresses it;
  - the static wind load on the deck, towers and cables, and the stability of the structure
    under it (with the frame and truss checks).
- **Generic propagation of errors and noise, applied by domain.** General tools in `Core`, each
  with a proved bound, then small kinds that apply them to a domain's usual chains:
  - error propagation: worst case over ranges (done: `robust`, `tolerance`), the usual
    first-order combination of standard uncertainties (done: `measurement-uncertainty`), and
    next a first-order estimate with a proved bound on what it neglects (the remainder of the
    linearisation over the input ranges), so that the quick estimate comes with a guarantee;
    correlated inputs;
  - sensitivity and conditioning: a proved bound on the relative change of a result per
    relative change of each input over the ranges, flagging the ill-conditioned cases (the
    difference of nearly equal quantities, a nearly singular system);
  - signal-to-noise through a chain: cascaded noise figures of amplifiers and mixers (Friis's
    formula), the quantisation noise of converters, the noise bandwidth of filters, the gain
    of averaging, with the claim that the signal-to-noise ratio at the output stays above a
    requirement. Applications: radio receivers (with `radio-link`), sensor chains (strain
    gauges, thermocouples, accelerometers with amplifiers and converters, with
    `adc-resolution`), the measurements of a control loop, audio and instrumentation.
- **Numerical computation against known issues.** A check for each classical failure of
  numerical computation, on the computation as given:
  - rounding: accumulation in sums, products and loops (`float-error-bound` and rounding step
    3 above), overflow and underflow (the conditions of each bound; `fixed-point-controller`
    for integers), catastrophic cancellation (a proved relative error of a difference);
  - linear algebra: ill-conditioned systems (done after the fact: `linear-system`,
    `sparse-system`; a priori, for small dense systems: `float-error-bound` with LU and
    `L D Lᵀ`; next, Cholesky's method and sparse factorizations);
  - time stepping: stability of explicit schemes (the step size within the stability region
    for each eigenvalue of a linear model, the Courant number of a transport scheme), and
    stiffness;
  - discretisation: grid convergence and order of accuracy (done: `grid-convergence`,
    `order-of-accuracy`), error estimators of finite elements (done for several elements);
  - iterations: convergence of fixed-point and Newton iterations, proved by contraction or by
    the Krawczyk test (done for systems of equations: `Core.Equations.Krawczyk`);
  - sampling and differentiation: aliasing and the noise of finite differences (see the
    pitfalls above).
- **Speed: fixed-point intervals** (measured 2026-12-16 on the shared machine; with exact
  fractions, native and interpreted checks were within 10 % of each other). A check spends its time in the
  number of operations on fractions, more than in their length: one Taylor series of `sin`
  costs 600 µs in exact fractions, 150 µs rounded to a grid at each step, 236 µs with Lean's
  `Dyadic`, and 10 µs on integers scaled by `2¹⁰⁰` (rounding by a shift). Plan:
  1. `Core.FixedPoint`: intervals whose ends are integers scaled by `2^p`, rounded outward,
     each operation proved to keep the true value inside. `sin` and `cos` sum their series on
     it, once per enclosure instead of three times; `arctan`, `arcsin` and slopes follow.
     Done: one series 600 µs → 300 µs interpreted; the slowest `robust` refusal 24 s → 7 s
     interpreted, 27 s → under 4 s native; every example gives the same verdict.
  2. Measured, not done: `Formula.enclose` on fixed-point intervals. On the defect formulas of
     `trajectory` (polynomials of 87 nodes, numbers of a few hundred bits) a prototype is 2.2×
     faster natively (167 µs against 362 µs per box, the constants converted once) and no
     faster interpreted, for a second formula tree, new proofs of every rule and new slopes.
     Not worth it now; `trajectory` gains more from fewer boxes (the cut search) and from
     sharing repeated sub-formulas.
- **Size: a light checker** (measured 2026-12-16). `englib-check` is 111 MB stripped (23 MB
  compressed, 91 MB of memory), because a program that uses any of Lean's own library starts
  all of it (the compiler included), and every Mathlib module does. The same checks without
  Mathlib and `Lean` make a program of a few MB. Plan, kind by kind (`docs/organization.md`,
  "Light checkers"):
  1. Done: JSON without `Lean` (`Englib.Run.Json`, same answers on every example), the shared
     driver, `englib-check-light` and its CI check, and every kind (405 of 405), most of them
     split by `scripts/lightify.py`, the rest by hand: matrices over `Rat` (`Core.MatQ`, with
     sums and pairs of index types), `Core.Formula`, ODE trajectories, power grids, modes and
     buckling, `Core.Linear`, steam, finite element error bounds, truss stability, pipe
     networks and nuclear validation (17.1 MB stripped, 3.9 MB compressed, 85 MB of memory,
     measured 2026-12-18; the same output as `englib-check` on every example).
  2. Done: `englib-check` is the light program (`CheckCert.lean`, with `requirements` and
     certificates without `kind`), in the release archives, the `englib-check` wheels, the image
     and the GitHub Action, which now builds only the checker; `englib-check-light` and
     `englib-check-fast` are gone. `scripts/englib-check` stays interpreted.
  3. In progress: real packages for the language helpers, each holding the native checker of
     its version, taken from the GitHub release and checked against its SHA-256
     (`packages/`). npm (`@englib/cert`, `@englib/check` and one package per platform, chosen
     at install) and crates.io (`englib-cert`, `englib-check` and one crate per platform, chosen
     by target) are published when a GitHub release is published (`npm.yml`, `crates.yml`).
     Maven Central (`englib-cert`, `englib-check` with one classifier jar per platform, copied
     out at first use) the same way (`maven.yml`). C++ and Fortran (done): a CMake package
     attached to each release, which downloads the checker when a project is configured
     (`cmake.yml`), and the Fortran helper as an fpm package (`fpm.toml`). Next: vcpkg and
     Conan.
  4. Then, field by field, the models' own computations that the checkers do not use yet.
- **Finite element error estimators.** Englib proves upper bounds (Prager–Synge: `bar-error`,
  `plate-error`, `tri-error`, `brick-error`), quantities of interest (`goal`), and, on triangles,
  a lower bound and a proved range for the effectivity index of a Zienkiewicz–Zhu estimate
  (`tri-error`, `lower` and `recovered`; done). The estimators of finite element programs (ZZ1
  and ZZ2 recovery, explicit residual, goal-oriented, constitutive relation error) are
  estimates, not bounds:
  Englib's place is to recompute them exactly and bracket their effectivity, never to trust
  them. Next:
  - linear elasticity in 2D and 3D: equilibrated stresses and the constitutive relation error,
    the vector form of Prager–Synge, so that ZZ estimates of stresses (what
    structural programs report) get the same proved range; then plates and shells (equilibrated
    stress resultants);
  - lower bounds and effectivity on `plate-error` and `brick-error`, and higher-order elements;
  - an explicit residual estimator recomputed exactly, its constants named and cited (it bounds
    the error only up to constants that depend on the mesh);
  - time-dependent heat conduction and coupled hydro-mechanics (space and time errors) once the
    steady problems are done.
- **Neural network verification.** `relu-bounds` (interval propagation, sound but loose) and
  `relu-proof` (case splits on neurons with Farkas multipliers at the leaves, the proofs that
  complete verifiers can produce, with lemmas, bounds proved once and used in the rest of the
  tree; done). Next:
  - readers for the proof files that existing verifiers write, where their format is stable;
  - inference in floating point (done for binary16, binary32 and binary64, sums in any order,
    with or without fused multiply-add: `relu-float-bounds`; bfloat16, mixed precision and
    hardware that flushes subnormal numbers to zero done 2026-12-25, field `subnormals`;
    integer quantisation: `quantized-net-bounds`; network graphs in a float format,
    `net-graph-float-bounds`, and the gap between a float network and its exact twin over a
    whole box, `relu-float-gap`, done 2026-12-25); the gap of a quantised network to its
    reference, `quantized-net-gap`, smooth activations in float graphs with a declared library
    accuracy (field `library`), and tighter float gaps, done 2026-12-25); next: a proof that the
    tighter gaps never exceed the old ones, tighter quantised gaps (propagated ranges), sums of
    similar terms (a depth bound on the summation tree);
  - other activations that are piecewise linear (done 2026-12-25: leaky ReLU of any slope,
    max pooling over any groups, global max pooling, in `net-graph-bounds` and
    `net-graph-slopes`) and properties with several linear constraints on the input (done
    2026-12-25: `relu-proof` fields `inputConstraints` and `claims`, a polytope cut from the
    box and several claims proved by one tree); next: smooth activations (sigmoid, tanh,
    softmax) with certified bounds of `exp` from `Core.Elementary`.
- **Variety reduction** (done: `Core.VarietyReduction`, kind `variety-reduction`, weak
  duality of the linear relaxation). Next: substitution rules given as a table (who may replace
  whom) as well as by comparing properties; a cost that falls with the quantity ordered;
  examples with real catalogs once their data are cited (`Core.Catalog`).
- **Sparse models from data** (done: `Core.SparseModel`, kind `sparse-model`: fit, irreducible,
  sparsest of a library of monomials, with Farkas certificates). Next: other library terms
  computed exactly by the checker (rational functions; bounds for `exp` and `sin` through
  `Core.Elementary`), several measured outputs at once (systems of equations), and a validity
  range for the model taken from the data (`Core.Validity`).
- **Statistical tests on data.** A test is a computation on the data (exact over `ℚ`) and a
  bound on a probability, both checkable; that the data are a random sample of the population is
  evidence. Candidates:
  - goodness of fit: chi-square (the statistic exact; its tail `P(χ²ₖ > x)`, for even `k` a
    finite sum times `exp (−x/2)`, bounded with `Core.Elementary.Exp`; odd `k` through the
    incomplete gamma function), Kolmogorov–Smirnov (the statistic exact; a tail bound that holds
    for every sample size, such as the Dvoretzky–Kiefer–Wolfowitz inequality, rather than
    tables of asymptotic values);
  - counts and proportions: exact binomial and Poisson tails (finite sums over `ℚ`), confidence
    intervals for a failure rate from tests with few or no failures, acceptance sampling plans;
  - means: Hoeffding and Chebyshev bounds (valid without assuming a distribution), then
    Student's t, whose quantiles need certified bounds of the incomplete beta function;
  - every bound or table of quantiles cited, never transcribed from memory. The claim is
    `p ≤ α` for the data given, not that the hypothesis is true.
- **Safety: redundancy, robustness and graceful degradation.** A safe design keeps working, or
  fails slowly and visibly, when a part is lost: a building stays up when a column is removed
  so that people can leave, a grid does not cascade into a blackout after one outage, a machine
  has a second path when the first fails. Englib has single points of failure
  (`Practice.SinglePoints`, `Core.Reliability.SinglePoint`), redundancy and availability,
  fault trees, N-1 security of DC power flows (`Electrical.Power.DCPowerFlow`, line and
  generator outages) and the static theorem for frames (`Civil.Frame.Plastic`). Next, in
  order of how directly they build on these:
  - **alternate load paths** (done for plane frames: `frame-removal`, `Frame.static_without`);
    next: space frames, after their own static theorem, and catenary action of damaged beams;
  - **ductile before brittle** (done for plane frames: `frame-ductile`, `Civil.Frame.Ductile`:
    shear after bending, strong columns and weak beams; and in general: `capacity-design`,
    `Core.Reliability.Hierarchy`, any free bodies with demands linear in the fuse forces, the
    frame joint check proved an instance; and with the demands proved from equilibrium:
    `frame-capacity-design`, `Civil.Frame.CapacityDesign`, a free body per protected part);
    next: space frames and trusses on the same identities, electrical selectivity and
    mechanical shear pins on the same core (the check is exact, and columns under axial force and bending are
    checked against a polygon inside their interaction domain: done);
  - **k failures of a network** (done for connection: `failure-tolerance`,
    `Practice.FailureTolerance`, routes sharing no link or part and a cut); next: performance
    rather than connection (the share of the demand still served after any `k` failures), one
    certificate per maximal failure set, with the search over sets of the `sparse-model`
    checker (losing fewer parts is never worse when the performance is monotone);
  - **cascades in power grids** (done in the DC model: `grid-cascade`,
    `Electrical.Power.Cascade`, the cascade after an outage shown to stop with bounded load
    shed, the flows of each stage proved unique); next: protection settings with delays and
    thermal margins as cited data, AC power flow, and all `k`-line outages at once;
  - **evacuation** (done as a flow over time: `evacuation`, `Civil.Evacuation`, a schedule
    through doors and stairs that takes everyone to a place of safety within the time
    available, nobody lost or counted twice); next: a lower bound on the time needed (a cut of
    the time-expanded network, so the schedule is shown to be the fastest), capacities as
    cited compliance data, the time available from fire models (evidence, through
    `Core.Validation`), fire resistance of members from `Civil.Fire` and the classes of
    materials as compliance data.
  These are claims about the models and scenarios given: which scenarios must be considered
  and with which factors is the design code's (cited by issuer, edition and clause), and that
  the list is complete is evidence.
- **Units**: connect `Quantity` to Civil (typed loads and coordinates).
- **Dimensional analysis** (done 2026-12-25: `Core.Dimensional`, Buckingham's Π theorem for
  any set of groups the checker finds complete, kinds `pi-groups`, `similitude` and
  `normalized-equation`). Next: groups with physical constants (`g`, `c`) held fixed, so that
  a model at the same gravity is checked without listing `g`; distorted models (different
  scales for lengths in plan and in height, as in river models) with the correction they need;
  normalized differential equations (derivatives scaled by the chain rule, checked rather than
  assumed); and the ranges of validity of a published correlation as a range of its groups,
  through `Core.Validity`.
- **Tooling**: CI (GitHub Actions with `lake exe cache get`), doc-gen4.
- **SciLean**: add `Englib.Bridge.SciLean` once a SciLean release targets
  the same Lean toolchain as Mathlib. Requires system BLAS
  (`libopenblas-dev`).
