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

## Order of work from 2026-12-31

The plan for the years after this list, with the state of research in verification and validation
(robotics and machine learning in detail), is in the [long-term plan](long-term-plan.md).

Englib has many small checks. The aim now is depth: take the result of a real simulation, at a real
size, and prove one total error for the prediction. The sections further down keep the full lists; this one
gives the order.

1. **One certificate per prediction** (first version done: `prediction`). It holds the numerical, input and model-form
   errors, kept apart, and proves the range of the real quantity against the requirement.
   The parts are *inside* the certificate and the bounds are read from the verified parts, so
   nobody can quote a smaller error than the one proved. See the first case below.
2. **Importers** of meshes and results: VTK (`.vtu`: done for plane triangles, `vtu_triangles`);
   Abaqus and CalculiX (`.inp`: meshes, sets and surfaces done for plane triangles and for tetrahedra,
   `inp_triangles`, `inp_tetrahedra`; result files of CalculiX, `.frd` and `.dat`, done: `read_frd`,
   `read_dat`); then FEniCS, and later FMI and SSP Traceability. An importer is a producer: it is never trusted.
3. **Finite element bounds at useful sizes**: faster checks (17280 triangles in about 8 seconds on
   several cores: done for `tri-error`), tetrahedra (done: steady heat,
   `tet-error`; elasticity, with average displacements and average stresses over a small region,
   `elastic-tet-error`; heat lost to the air, `exchange` in `tet-error`; heat over time,
   `tet-heat-error`), and steel that saturates on triangles, as in motors and transformers (done:
   `nonlinear-tri-error`), and a conductivity that depends on the temperature (done:
   `nonlinear-tet-error`), and collapse loads of perfectly plastic plane bodies with a lower and an
   upper bound, with or without friction (done: `plane-collapse`); next: collapse in three dimensions,
   and contact (arXiv:2602.01636).
4. **Reachability and barrier certificates** for control and hybrid systems: polynomial barrier
   functions by sums of squares, in continuous and discrete time (done: `barrier`); next: barriers
   that hold only inside a region, disturbances and inputs, switching between modes, and reachable
   sets over a finite time.
5. **Recorded signals** checked against requirements with times (signal temporal logic): test logs, and
   models that are validated again while in service (done: `signal-requirement`); next: past-time
   operators, combinations of several signals, and logs checked as they arrive.
6. **Proof formats of other tools**: VIPR for integer programs (done: `vipr`), then duals of
   semidefinite and second-order cone programs (done: `cone-program`), and larger VIPR files read
   from disk.
7. **Uncertainty with a guarantee**: probability boxes (done: `exceedance-probability`), Monte Carlo with a confidence bound (done for a
   mean: `sample-mean-bound`; for a probability: `failure-probability-bound`), Sobol' indices of
   polynomial models (done: `sobol-indices`).
8. **Functional safety numbers**: probability of failure of redundant architectures (done for
   channels proof-tested at intervals with common causes: `demand-failure-probability`, proved from
   its stated model). Next: tests at staggered times, imperfect proof tests, the frequency of failure
   in continuous demand, and a review by a functional safety engineer.

After these, three foundations. They are large, other projects work on them too, and each is part of the plan:

9. **A general library of units.** `Core.Units` uses the dimensions of Physlib. Done in `unit-consistency`:
   exact US customary and sea units, and conversions from scales that do not start at zero (°C, °F,
   gauges). Next: units of every field with
   exact conversion factors, each cited; temperatures with an offset, logarithmic units and angles;
   typed quantities in the models themselves, field by field; units in the certificates, checked and
   converted by the checker and not only printed. Missing pieces go to Physlib when they are general.
10. **Training of neural networks.** Englib checks trained networks, and one recorded step of gradient descent
    (`training-step`, squared loss). Next: cross-entropy and Adam; a bound from the rounding of the
    training arithmetic in place of the stated tolerance; that the data for training, calibration and test are disjoint; training that carries a
    certificate (interval and slope bounds in the loss, checked at the end); bounds on what one
    example can change, for privacy and unlearning. See also "What the training did" below, and TorchLean
    (arXiv:2602.22631), whose definitions we should share where we can.
11. **A full theory of floating point.** `Core.Float` has an exact model of rounding for the kinds that need it.
    Next: every IEEE 754 operation and rounding direction, with infinities, NaN, signed zeros
    and subnormal numbers; fused multiply-add, division and square root; error-free transformations and compensated sums;
    elementary functions with a stated error; bounds for the loops of numerical
    linear algebra; a link to the binary the compiler makes. A shared theory is better than another one:
    compared in January 2027, [FloatLib](https://github.com/lean-dojo/FloatLib) (arXiv:2609.19352, MIT)
    already covers most of this list, and FloatSpec ports Flocq. Done: a separate project,
    [`bridges/floatlib`](../bridges/floatlib/README.md), proves that `Core.Float`'s rounding (to
    nearest, up and down) is FloatLib's. Next: infinities and overflow there, and the checkers that
    can use FloatLib's theorems about operations, rather than write the theory again.

Next to all of these: a public **benchmark** of right and wrong solver results, showing what Englib
finds and what a grid study misses (started: [`benchmarks/solver-results`](../benchmarks/solver-results/README.md),
one plate, eight programs; next: solvers written by others and by AI models without a mistake planted,
other problems); a **version field** in certificates; a **review record** for
each kind (who compared the statement with which source); and case studies with engineers outside
the project.

### The first case: a heated plate, from solver file to verdict

Done: [`heated_plate.py`](../examples/python/heated_plate.py), [`prediction`](kinds/prediction.md).

*Question.* A plate has a heat source and a cooled edge. Is the average temperature rise under the source
below its limit, for every power and conductivity in their ranges, in reality and not only in the model?

| Part | Comes from | What the checker reads from it |
|---|---|---|
| numerical error | a `tri-error` certificate with a `goal`, built from the solver's `.vtu` file | the range of the exact solution's average at the reference inputs |
| input ranges | the power (a load) and the conductivity (a coefficient), each with a reference and a range | the range of the exact model over the ranges: the problem is linear, so the answer scales with load / coefficient |
| model-form error | a `few-tests-validation` certificate on the error of the model | the greatest error, on a domain that must cover the input ranges |
| requirement | lowest and highest value allowed | the verdict |

*What it proves.* For every input in the ranges, the real quantity is within the exact model's range widened by
the model-form error, and that is within the requirement. A refusal says which of the three parts takes the most
room, so that the engineer knows whether to refine the mesh, measure an input or make a test.

*What stays evidence.* That the mesh and loads are those of the part, that the tests were read correctly, and that the
slopes assumed for the model's error are right.

*Limits of the first version.* Steady linear problems in the plane, with `c = 0` and fixed values of 0, and
inputs that scale the whole load or the whole coefficient. The next versions take other numerical parts
(elasticity, bricks) and inputs that act on a part of the region.

## Verification and validation: the methods to add

Englib's part in verification and validation is the part that can be checked exactly: a
producer (a solver, a verifier, a statistics package, a training pipeline) does the search and
writes its evidence; the checker recomputes what is cheap and proves the claim from it. The
methods below are the state of the art that fits this pattern, in the order we mean to take
them. Each item says what the certificate would hold and what stays evidence. Works are cited
only if they are freely readable; a standard is named by issuer and designation, and a kind
built on one cites its edition and clause from the official text, never from memory.

### Shared methods (`Core`), used by every field

- **Code verification** (is the program solving its equations?). Done: observed order of
  accuracy and grid convergence (`order-of-accuracy`, `grid-convergence`,
  `cohort-convergence`). The method of manufactured solutions for linear operators and polynomial solutions
  (`manufactured-solution`, done 2026-12-25). Next: nonlinear operators, systems of equations
  and rational solutions; convergence in time and in space together; the
  observed order when the three grids are not in a constant ratio, with the bracket of the
  root proved; a second rule of `grid-convergence` for noisy series on more than three grids, by
  least squares (Eça and Hoekstra, DOI 10.1016/j.jcp.2014.01.006): like the first rule it is an
  estimate recomputed exactly, not a bound of the error; conservation checks of a discrete scheme (mass, momentum, energy summed over
  the cells of the result, exactly).
- **Solution verification** (how large is the numerical error of this run?). Done: proved
  bounds for several finite elements, residual bounds of linear systems, Krawczyk's test for
  nonlinear systems. Next: equilibrated-flux bounds for elasticity, plates and shells (see the
  finite element entry below); residual and dual-weighted bounds for time stepping; a
  posteriori bounds of eigenvalues from both sides (done for natural frequencies: `mode-residuals`,
  `mode-frequencies`; next, **buckling loads**, by the
  same exact count: `K − λ G` positive definite at a load factor `λ` shows that no buckling occurs
  up to it, and one displacement that makes it negative shows buckling below it; then problems
  with a singular mass matrix); iterative solvers stopped early (the algebraic error separated from the
  discretisation error).
- **Reachability and invariants** (does the model stay in its safe set, for every input?).
  Done: invariant ellipsoids, sums of squares, linear loops in floating point. Next: zonotope
  and polynomial-zonotope flowpipes of linear and polynomial systems, checked step by step
  (the producer gives the sets, the checker proves each inclusion); Taylor models with a
  proved remainder for nonlinear vector fields; barrier certificates (polynomial, by sums of
  squares; piecewise affine, by linear programs); control barrier functions with input limits;
  hybrid systems with guards and resets (an invariant per mode and a proof at each jump).
- **Uncertainty quantification.** Done: worst case over ranges, first-order combination,
  failure-probability bounds, the area validation metric (`area-metric`). Next: the
  propagation of distributions with a guarantee, in three steps of increasing cost:
  probability boxes and interval-valued probabilities (sound for any dependence between the
  inputs, by the Fréchet bounds); polynomial chaos with a proved truncation bound for
  polynomial models (the moments are exact rational numbers when the inputs' moments are);
  Monte Carlo results accepted with a distribution-free confidence bound (Hoeffding,
  Clopper–Pearson, the Dvoretzky–Kiefer–Wolfowitz band), the sample being evidence. Then
  first-order and second-order reliability (the design point checked as a constrained
  optimum, the linearisation error bounded over a region), subset simulation and importance
  sampling accepted only with their variance bound, and Sobol' sensitivity indices of
  polynomial models computed exactly.
- **Validation against experiments.** Done: `validation-comparison`, `paired-comparison`,
  `area-metric`, `calibration-line`, `calibration-chain`, validity ranges
  (`Core.Validity`), and a bound over the whole domain from a few tests with assumed trends or
  greatest slopes, in physical inputs or dimensionless groups (`few-tests-validation`, done on
  2026-12-27). Plans of tests (done on 2026-12-27): what a plan estimates and what it confuses
  (`design-of-experiments`), every combination of a few options in some test (`covering-array`),
  how far a plan is from the best (`optimal-design`). Next, to need few real tests: the error of a model of physics from the residual of
  its equations (arXiv:2210.03426, arXiv:2502.20336); the greatest probability of failure that is
  compatible with the tests (arXiv:1009.0679); then the validation hierarchy as a checked structure (unit problems,
  benchmarks, subsystems, the system; each level's evidence named, coverage of the
  application's range of parameters proved by a hull or a box in the dimensionless groups of
  `Core.Dimensional`); extrapolation flagged and refused by the type; calibration kept apart
  from validation (the same data may not serve both: a check on the identifiers of the data
  sets); Bayesian calibration results accepted as data with the posterior's checks that can be
  redone exactly (credible intervals of conjugate models, exact for the normal and the
  beta–binomial cases).
- **Credibility and assurance.** Done: `nasa-credibility`, `risk-informed-credibility`,
  `pcmm`, `assurance-case`, `requirements`. Next: the tracing from each credibility factor to
  the certificates that support it (a factor's level may not exceed what its evidence
  supports); assurance-case patterns for learned components (below); a single report that
  joins the code-verification, solution-verification, validation and uncertainty certificates
  of one prediction and proves the total bound it states (numerical + input + model-form, the
  three kept apart as the validation standards require).
- **Proof formats of other tools.** A checker is most useful where producers already write
  proofs. Done: Farkas multipliers, sums of squares, Krawczyk data, case trees. Next: LRAT
  proofs of propositional unsatisfiability (for logic, scheduling and configuration kinds),
  VIPR certificates of mixed-integer programs (branch-and-bound trees with dual bounds; for
  `variety-reduction`, unit commitment, layouts), Alethe proofs of SMT solvers for linear
  arithmetic, dual certificates of second-order cone and semidefinite programs with the
  rounding to exact numbers done by the producer and checked here.
- **Statistics on data**: the entry "Statistical tests on data" under Next.

### By field

Each line gives the next methods beyond what the field has today
([classification.md](classification.md) lists the fields and their modules).

- **Civil and building**: limit analysis as linear and second-order cone programs with both
  theorems (a static and a kinematic certificate bracket the collapse load; done for trusses
  and plane frames, next slabs by yield lines and equilibrium fields, masonry arches by
  thrust lines, slopes and footings by the two bounds); shakedown under variable loads
  (Melan's theorem, a residual stress field as the certificate); geometric nonlinearity
  (a bound on second-order effects, then a proved bracket of the critical load from an
  eigenvalue enclosure); response spectrum and time-history checks with the time-integration
  error bounded (Newmark's scheme: stability and period error for the step used); progressive
  collapse beyond one removed member; structural reliability by first-order methods with the
  linearisation bounded; model updating from measured modes accepted with its residuals
  (`mode-residuals` on the updated model).
- **Mechanical and materials**: fatigue under variable amplitude (rainflow counting recomputed
  exactly, the damage sum proved for the counted cycles; multiaxial criteria as cited laws);
  fracture (stress-intensity bounds from path-independent integrals computed on two paths,
  crack growth integrated with a proved bound); contact and friction as complementarity
  problems (the solution checked by its complementarity conditions, which are exact);
  plasticity return maps (the stress on or inside the yield surface, the flow rule's
  consistency); homogenisation with the Voigt–Reuss brackets (done: `composite-modulus`) and the
  tighter Hashin–Shtrikman ones, a computed effective stiffness being refused outside its
  bracket; tolerance stack-ups with statistical claims that state their assumption.
- **Fluid and thermal**: conservation of mass, momentum and energy over the cells of a result;
  boundedness and monotonicity of transported scalars (a discrete maximum principle, checked
  on the scheme's coefficients); entropy inequalities of compressible schemes; proved bounds
  for laminar benchmark flows; turbulence models only as validated models with a validity
  range in their dimensionless groups; radiation view factors (reciprocity and summation,
  exact); heat-exchanger networks by pinch analysis (the minimum utility as a linear program
  with its dual).
- **Control**: integral quadratic constraints (the multiplier and the matrix inequality in
  exact numbers), structured singular value upper bounds with their scalings, gain and
  phase margins proved from a Nyquist enclosure, model predictive control (recursive
  feasibility and stability from a terminal set and cost, each an inclusion or an
  inequality the checker proves; explicit laws checked region by region), contraction metrics,
  observers and Kalman filters (the Riccati solution checked, the error bound of a fixed-gain
  filter), sampled-data and event-triggered loops, and the closed loop with a learned
  controller (below).
- **Electrical, electronics and communications**: optimal power flow with a convex relaxation
  and its dual (a proved lower bound of the cost, the gap to the operating point stated),
  transient stability by energy functions, security under two outages, harmonic limits;
  circuit equivalence and timing (static timing as longest paths, checked), bounded model
  checking of digital designs with LRAT proofs, error-correcting codes (minimum distance by a
  certificate), link budgets with fading margins as cited models, schedulability of real-time
  tasks (response-time analysis as a fixed point, checked).
- **Chemical, process and biotechnology**: mass and energy balances with reaction invariants
  (atoms and charge conserved by every stoichiometry; data reconciliation as a weighted
  least-squares problem with its optimality conditions, gross-error tests);
  thermodynamic consistency of equilibrium data (the Gibbs–Duhem relation as an integral test
  with a bound), steady states of reactors enclosed by Krawczyk's test and their stability by
  the eigenvalues' enclosure, multiplicity excluded by a degree argument on an interval;
  runaway criteria as cited laws; pharmacokinetic and bioprocess models with positivity and
  mass conservation proved for the compartment structure.
- **Aerospace, automotive and maritime**: flutter and divergence margins from an eigenvalue
  enclosure of the aeroelastic model, loads envelopes (every case of a table covered),
  trajectory and reentry corridors by reachability, mass properties and stability margins
  with ranges; functional safety (fault trees: done, `fault-tree`; next, common causes, Markov models
  of repairable systems with exact steady states, minimal cut sets proved complete) and the
  safety of the intended function for driving automation (scenario coverage as a checked
  combinatorial claim, not a claim about the world); intact and damage stability with the
  curve integrated exactly on the given offsets, seakeeping only as validated models.
- **Biomedical**: the credibility of computational models of devices (risk-informed, done;
  next, the mapping from each activity to its evidence, with applicability of the validation
  to the context of use as a range check), in-silico trial cohorts (coverage of the patient
  parameters, `cohort-convergence` done), dose calculations with units and limits, alarm
  logic as state machines with LRAT proofs.
- **Environmental and resources**: water-quality and air-dispersion models with conservation
  and positivity proved, calibration and validation periods kept apart, hydrological models
  judged by cited efficiency criteria recomputed exactly, life-cycle inventories as linear
  systems with their residual, reserves and grades with sampling bounds.
- **Geomatics and metrology**: least-squares adjustments (the normal equations' solution
  checked by its residual, redundancy and reliability numbers recomputed, outlier tests with
  their distribution's tail bounded), traceability chains with uncertainty budgets (done) and
  the Monte Carlo propagation of distributions accepted with a confidence band.
- **Manufacturing and nanotechnology**: process capability with confidence bounds,
  acceptance sampling plans (exact binomial and hypergeometric tails), gauge repeatability and
  reproducibility as a variance decomposition recomputed exactly, tolerance analysis in 3D,
  scheduling and cutting plans with VIPR or dual certificates.
- **Finance and engineering practice**: risk measures with their estimation bound, cash-flow
  claims under ranges of rates (done for points), project networks (shortest plans, done: `schedule`; next,
  resource-constrained schedules with a proved lower bound), requirements coverage and
  hazard logs traced to evidence.

## On site: what goes wrong, and what a check reports

Errors found on a building site are costly because they are found late. For each problem below, a
check should do four things: **detect** it, or say that the data cannot detect it; **reject** the
result with the reason in words; **name** what is wrong (which measure, wall, delivery or step);
and **propose a fix**. The tool outside Englib searches for the fix and the checker verifies it
like any other claim, so a proposed fix is never applied unseen and never trusted. A check that
passes states the smallest fault it would have caught, and never that a structure is safe.
Limits that come from a standard or a contract are inputs with their issuer, edition and clause,
reviewed before they are written into Englib.

### Measuring and setting out (first)

The kinds, in order: `linear-range` (done: what the measures force on any quantity, with free
unknowns and ranges, and the smallest mistake that is always seen), `least-squares` (done: the
adjusted values and their uncertainty), `minimal-conflict` (done: a smallest set of measures and
assumptions that cannot all hold), `hypothesis-test` (done: an assumption rejected, or kept with a
departure that would certainly have shown), and
`distance-network` (done: distances between points near their drawing positions, in 2D or 3D).

| What goes wrong | Report and proposed fix | Today |
|---|---|---|
| A misread, swapped digits, a wrong unit (cm for mm) | the suspect measures; a corrected value that restores agreement, to be measured again | `linear-range` for linear measures, `robust` for closed formulas |
| A distance taken to the wrong face or point | as above, with the offset that would explain it | new |
| An instrument out of calibration, a wrong reference point of a laser | the common offset or scale that explains the residuals; recalibrate | `calibration-chain`, `uncertainty-budget` |
| Temperature or sag of a tape; a slope distance taken as horizontal | the correction with its range; apply it | `slope-reduction`, `curvature-correction` |
| A corner not square, a wall not straight or not plumb, a floor not level, a varying thickness | the assumption rejected, with the departure the measures require | new: `hypothesis-test` |
| Too few measures: a shape that can still move, or a mirror image that fits as well | the unknowns that are not fixed; which measure to add | new; `testability` has the same idea for tests |
| A traverse or a levelling loop that does not close | the misclosure against the stated tolerance; the legs to repeat | `traverse`, `levelling-loop` |
| Points mapped to the wrong system or a moved control point | the control points that land too far | `helmert-fit` |
| Old and new campaigns mixed, a structure that moved between them | the measures that agree only within one date; split or measure again | new |

### Building as designed

| What goes wrong | Report and proposed fix | Today |
|---|---|---|
| As built differs from the drawing beyond tolerance | each element out of tolerance, by how much; the adjustment that keeps neighbours within theirs | `tolerance`, `dimension-chain` for drawings; new for surveys |
| Errors that add up (storey heights, stairs, prefabricated parts that do not fit) | where the sum leaves its range; which part to change | `tolerance`, `fit` |
| Two things in the same place (ducts, beams, reinforcement); too little clearance or cover | the two items and the overlap; a free position | new |
| Quantities ordered or billed that do not match the geometry (area, volume, earth moved) | the item and the difference | `parcel-area`, `map-area`; new for volumes |

### Materials, execution and safety

| What goes wrong | Report and proposed fix | Today |
|---|---|---|
| Deliveries and test results that do not meet the specification (strength, grading, certificate of a bar or bolt) | the batch and the criterion it fails; where it was used | new: acceptance rules need a cited source |
| Loading or removing props before concrete has gained strength | the earliest allowed time from temperature records | new: maturity, needs a cited model |
| A lift outside the crane's chart, wind above the limit | the lift and the limit; a lighter split or a shorter reach | `lifts` |
| Compaction, excavation, slopes and shoring outside design assumptions | the assumption that no longer holds; which design check to redo | `footing`, `retaining-wall`, `dry-slope` for the design; new for the link to records |
| Steps done in the wrong order, or without the inspection that must come first | the step and the missing one; a valid order | `schedule` for durations; new for inspection points |
| A change on site not carried into the calculations | the checks whose inputs changed, to be run again | new: certificates that name their inputs |
| Movement or cracks growing over time | the reading from which the trend exceeds its limit | `conformal-shift-monitor` for model scores; new for measurements |

### Records

A claim is only as good as its inputs, so the checks of records come with each group above:
duplicated or missing readings, units and dates that do not match, a result computed from a
version of the drawing that is no longer current, and a report that quotes a number other than
the one certified. Each names the record and refuses the result until it is corrected.

## Machine learning

The claims worth checking about a learned model are of five kinds, and they need different
evidence: what the network computes on a set of inputs (verification proper); what the
deployed arithmetic does to it; how the model behaves on the data distribution (statistics);
what the training did (data and optimisation); and whether the system that contains the model
is safe (control, monitoring, assurance). Englib takes them in this order. Reference points:
the benchmarks and the property format of the verification competition (arXiv:2301.05815;
networks in ONNX, properties in VNN-LIB), and for the regulatory side the documents listed at
the end.

**Done.** Interval propagation (`relu-bounds`), linear slopes (`net-graph-slopes`), case
splits with Farkas multipliers and lemmas (`relu-proof`, with polytope inputs and several
claims), or with backward linear bounds that the checker computes from slopes, for the ranges of the
neurons and at the leaves, network graphs with convolutions, residual connections, leaky ReLU, max pooling,
sigmoid, tanh and softmax (`net-graph-bounds`), floating point in dense networks and graphs
(`relu-float-bounds`, `net-graph-float-bounds`, mixed precision, bfloat16, flushing
subnormals, smooth activations with a declared library accuracy), integer quantisation
(`quantized-net-bounds`), and the distances between a network as run and its reference
(`relu-float-gap`, `quantized-net-gap`), the distance between two networks of the same shape
(`relu-equivalence`), claims on a network as it runs, in floating point or in integers
(`relu-deployed`, and `net-graph-deployed` for graphs in floating point), at least one of several claims at each input (`relu-proof`,
`anyOf`), VNN-LIB queries read by the checker and proved ([vnnlib.md](vnnlib.md),
`vnnlib-proof`), case trees of other
verifiers used as a guide (APTP files), exact
confidence bounds of an error rate (`error-rate-bound`) and split conformal prediction
(`conformal-coverage`), all done by 2026-12-25.

### 1. What the network computes

- **Linear relaxation with optimised slopes** (the family of arXiv:1811.00866 and
  arXiv:1711.00851): the producer gives a lower and an upper slope per neuron and, for the
  optimised variants, the multipliers of the split constraints (arXiv:2103.06624); the checker
  propagates the linear bounds backwards in exact arithmetic. Done for dense ReLU networks
  (`relu-proof`, nodes `ranges` and `backward`) and for network graphs with convolutions, residual
  connections and pooling (`net-graph-proof`, `net-graph-deployed`); with lines for the sigmoid and tanh; next: products and divisions, by lines the checker proves on the interval, multipliers of
  splits, and bounds proved once and shared between the cells of a split.
- **Branch and bound with these bounds as leaves**: `relu-proof` closes a leaf by Farkas
  multipliers of the triangle relaxation; next, leaves closed by a slope certificate (cheaper
  to check on large networks), input splitting for low-dimensional inputs, and a measured
  checking cost near-linear in the size of the tree times the network.
- **Readers for existing proof formats**, where stable: the unsatisfiability proofs of
  complete verifiers (case trees without bounds are read, and help little; next, formats that
  carry bounds or multipliers), and the VNN-LIB property files, so that a competition instance and its
  proof become one certificate without hand translation.
- **Mixed-integer formulations** (arXiv:1711.07356): a branch-and-bound tree with dual bounds
  in the VIPR form, for the properties that need exact answers (the largest output, the least
  adversarial distance) rather than a yes or no.
- **Semidefinite relaxations** (arXiv:1811.01057) and **Lipschitz constants**
  (arXiv:1906.04893): a certificate is a positive semidefinite matrix in exact numbers,
  checked by an `L D Lᵀ` factorization as the Lyapunov kinds do. First the global constant of
  a network in the 2-norm (products of exact bounds of the layers' norms, then the
  semidefinite bound), then local constants over a box. Networks that are 1-Lipschitz by
  construction (orthogonal or norm-bounded layers) get a direct check of each layer and a
  robustness radius from the margin, with the float gap added.
- **More architectures**: attention and transformers (arXiv:2002.06622: bounds through the
  products of two variables and the softmax, which `net-graph-bounds` now has the pieces
  for), recurrent networks unrolled over a horizon and by an invariant, graph networks,
  normalisation layers at inference, piecewise-polynomial activations, binarised networks (a
  propositional encoding with an LRAT proof), tree ensembles (arXiv:1906.03849: exact
  robustness of trees and boosted ensembles by a clique argument the checker can redo), and
  Gaussian-process and kernel models (their predictive mean is a finite sum: bounds over a
  box by interval arithmetic with `Core.Elementary`).
- **Properties beyond a box**: robustness radii in the 1-, 2- and ∞-norms; monotonicity in an
  input and convexity (signs of the Clarke Jacobian over the box, from the slope bounds);
  equivalence of two networks (pruned, distilled, retrained, or converted between
  frameworks) as a bound on the difference of their outputs over a box, which is the float
  and quantised gap generalised to any pair; output ranges that feed another kind (the
  network as a component of a controller or of a design check, with its proved range as the
  other kind's input range); invariance to a transformation given as a set (rotations and
  brightness, enclosed by intervals of the transformed pixels).
- **Models of physics** (surrogates and physics-informed networks): an a posteriori bound of
  the residual of the differential equation over the domain, by interval bounds of the
  network's derivatives, then the error bound of the equation's stability estimate; this
  turns a surrogate into a solution with a proved error for the linear elliptic and parabolic
  problems Englib already bounds. Conservation and positivity of a learned closure proved
  over its input range; operator networks on a finite set of sensors as a finite network.

### 2. What the deployed arithmetic does

- Next for floating point: a proof that the tighter gaps never exceed the old ones; sums of
  similar terms with a bound by the depth of the summation tree; libraries' fused and
  vectorised kernels (blocked summation orders are already covered by "any order"; next, the
  products accumulated in a wider register); convolution by fast transforms or Winograd's
  scheme, which are different computations and need their own error bound.
- Next for integers: the requantisation rules of the common runtimes written as named,
  versioned laws (as design checks name theirs), per-channel scales, saturating additions of
  residual connections, lookup-table activations checked entry by entry, and the gap to the
  reference with the propagated ranges.
- Compiler and conversion equivalence: the same graph before and after an exporter's or an
  optimiser's rewriting (constant folding, fusion of a normalisation into a convolution: an
  exact identity the checker proves on the weights), so that what was verified is what runs.
- Hash-bound artifacts: a certificate names the network file by its SHA-256 (done for
  arrays); next, the ONNX file itself read by the checker for the operators it supports,
  without a producer in between.

### 3. Statistical claims on data

A test set is a sample: a claim about the population is a probability bound, with the sampling
as evidence. All of these are exact finite computations plus a cited inequality.

- **Accuracy and error rates** with a confidence bound that holds at every sample size
  (Clopper–Pearson; Hoeffding and empirical Bernstein for bounded losses), several metrics at
  once with a correction for multiplicity, and a comparison of two models on the same items
  (an exact sign test).
- **Conformal prediction** (arXiv:2107.07511): the checker recomputes the scores' quantile on
  the calibration set and proves the stated coverage `1 − α` for exchangeable data; then
  conformal risk control (arXiv:2208.02814) for losses other than miscoverage, and the
  weighted form for a known covariate shift. Exchangeability stays evidence.
- **Randomized smoothing** (arXiv:1902.02918): from the counts of the samples, a proved lower
  confidence bound of the top class's probability and the certified radius it gives, in exact
  arithmetic (done: `smoothing-radius`); the sampler and its seed are evidence. Next: classes
  other than the first bounded one by one, and other noises and distances.
- **Calibration**: expected calibration error on a binning, with its sampling bound; reliability
  of predicted intervals.
- **Generalisation bounds that are not vacuous** (arXiv:1703.11008): a PAC-Bayes bound checked
  from the empirical loss, the divergence between prior and posterior and the sample size (an
  inversion of the binary relative entropy, enclosed by `Core.Elementary`); compression
  bounds for pruned and quantised models.
- **Distribution shift and operational domain**: membership of an input in the validated
  range (`Core.Validity`: a box, a hull, a union of cells with enough data in each), coverage
  of the operational design domain by the test set as a combinatorial claim (every
  combination of `t` conditions present: a covering array, checked exactly), and
  out-of-distribution monitors with a proved false-alarm rate on the calibration data.
- **Fairness and privacy** as checkable quantities: group metrics with confidence bounds on
  given data; the privacy accounting of noisy training (arXiv:1702.07476: the composition of
  Rényi bounds over the steps and the conversion to `(ε, δ)`, recomputed exactly from the
  noise scale, the sampling rate and the number of steps).

### 4. What the training did

- **Data**: the data set bound by hash; splits proved disjoint (by identifiers or by hashes of
  the items, so that a leak between training and test sets is refused); label and schema
  constraints; coverage of the declared ranges; duplicates.
- **Poisoning**: robustness of a prediction to `k` changed training items by partition and
  vote (arXiv:2006.14768: the checker recounts the votes of the base models and proves the
  certified number of items), for models trained that way.
- **Certified training** (arXiv:1805.12514 and later): nothing to prove about the training
  itself; the resulting network is checked by section 1, and this is how networks large
  enough to matter become verifiable. The producers' side (`englib_cert`) should offer a
  bound-propagation pass that writes the slope certificates directly from a training run.
- **Reproducibility**: a training log as an `error-accumulation` claim is out of reach; the
  checkable part is that the stored weights are those evaluated (hashes) and that the
  reported metrics are those recomputed from the stored predictions.

### 5. The system around the model

- **Closed loops with a learned controller**: reachable sets of the plant and the network
  together over a horizon (the network's output range from section 1 as the plant's input set
  at each step; then relational bounds that keep the dependence), and invariants; the
  benchmark problems are those of the verification competitions for systems with neural
  controllers.
- **Learned certificates** (arXiv:2005.00611, survey arXiv:2202.11762): a Lyapunov, barrier or
  contraction function given as a network, with the decrease condition proved over the region
  by the verifiers of section 1 (a property with several linear and bilinear terms: the
  polytope form of `relu-proof`, then quadratic forms by slopes). The search by
  counterexamples is the producer's; the proof is one certificate.
- **Runtime assurance**: a simplex architecture checked as a hybrid system (the switch to the
  verified fallback happens inside its invariant set); monitors with a proved detection
  bound; a shield for a learned policy as a state machine with its safety proved.
- **Reinforcement learning**: policies on finite models with exact value bounds (a linear
  program's dual), safety of a policy on an abstraction with the abstraction's error bound.
- **Language models and other very large models**: out of scope for proofs about the network;
  in scope are the statistical claims of section 3 on evaluation sets and the checks of what
  surrounds them (schemas of outputs, units and ranges of numbers they produce, a design
  checked by its own kind whoever proposed it). An answer that is a design is verified as a
  design.
- **Assurance cases for learned components**: the argument from data requirements, through
  the verification and statistical certificates above, to the system claim, with each leaf an
  Englib certificate or named evidence (`assurance-case`). Documents to align the factors
  with, each to be cited by edition and clause when a kind uses it: ISO/IEC TR 24029-1 and
  ISO/IEC 24029-2 (robustness of neural networks), ISO 21448 (safety of the intended
  functionality), ISO/PAS 8800 (road vehicles, artificial intelligence), UL 4600 (autonomous
  products), the concept paper of the European Union Aviation Safety Agency on machine
  learning applications, Regulation (EU) 2024/1689, and for models of physics the validation
  standards ASME V&V 10, V&V 20 and V&V 40 and NASA-STD-7009.

### Order of work

Compared with the state of the art of December 2026 (the report of the verification competition,
arXiv:2611.24114, and the works cited below), Englib is ahead in certainty (exact arithmetic, a
proved checker, rounding in any order, claims on data) and behind in size. Done on 2026-12-26: tree
ensembles (`tree-ensemble-proof`), integer networks with convolutions and the named rounding rules
of the common runtimes (`quantized-graph-proof`), ONNX files and VNN-LIB 1 and 2.0 read by the
checker (`onnx-vnnlib-proof`; 396 of 431 competition instances of a suitable size answered),
products of two variables with lines, and with them the softmax, exponentials, reciprocals, sines
and small attention blocks (in the graph kinds), and monitoring in service
(`conformal-shift-monitor`, `conformal-alarm`, `conformal-groups`, `conformal-risk-control`). Done on
2026-12-27: networks about ten times larger, with up to 256 backward bounds in one sweep on packed
integers (`Core.NeuralNet.GraphFast`; 13,000 ReLUs, 5 million weights, attention with 32,000
products), and bounds of the difference of two networks that are nearly the same. Next:

1. **Size**: exact fractions of a network kept packed (they are now most of the memory of dense
   networks); exact bounds of the difference of two ReLUs of opposite known signs, for the 27 pairs
   of nearly equal networks without an answer; tensors of more than 2²⁴ entries that are nearly all
   0; proofs of propositional problems. `hints` of a verifier (α,β-CROWN on a processor, done on
   2026-12-27) bring nothing at the present sizes: to be tried again on a graphics card with larger
   networks.
2. **Integer networks** (done on 2026-12-27: the gap to the original for graphs in
   `quantized-net-gap`, and the comparison of the laws with ONNX Runtime, LiteRT and CMSIS-NN on
   x86-64, `scripts/compare_runtimes.py`): closer gaps for deep networks and for max pooling (linear
   forms for the difference of two maxima), table lookups, the additions of ONNX Runtime and
   XNNPACK, and the same comparison on Arm processors.
3. **Closed loops with nonlinear plants** (done on 2026-12-27 in `neural-loop`: products and sines,
   and differential equations at every real time): delays and uneven sampling, more than three states,
   regions other than boxes; learned Lyapunov functions and barrier functions; error bounds of
   models of physics.
4. **Products in ONNX files**, longer attention blocks (arXiv:2002.06622), power networks.
5. **Robustness by a Lipschitz constant** (arXiv:2505.06958, and with rounding arXiv:2603.13334):
   a small computation for each answer, on networks trained for it; then semidefinite bounds.
6. **Evidence for assurance**: which objective of a standard each kind of certificate supports,
   clause by clause, with the mapping reviewed.
7. **Perception**: changes of brightness, contrast, position and angle as sets of inputs, and
   claims on the boxes of an object detector.
8. **Monitoring**: changes of spread and not only of level, a fixed reference sample, and several
   scores at once.

Also open: equivalence of networks of different shapes and exporter identities on graphs, smoothing
with other noises, data and privacy accounting.

## Robotics

The methods, the state of research and 22 steps are in the
[long-term plan](long-term-plan.md#robotics-the-steps). Done: links and frames with turning and sliding
joints, and the clearance of every moving body at every time of a motion (`robot-clearance`: also
several robots and moving obstacles on one clock, with errors of the joints and delays; it
reads robot descriptions in URDF and spline paths), and the mass and inertia of each link
(`robot-inertia`: a real body can have them, or proof that none can), and how far the tool can be
from its target for every combination of the errors (`robot-pose`), and the speeds of the tool and
of the joints at every time of a motion (`robot-speed`), and the distance to a person while the robot
slows down in steps (`robot-separation`: physics only; the formula of a standard comes later, with
its edition and clause, after a review), and the torques that the joints need
(`robot-torque`: no friction and no inertia of the motors yet). Order of the next steps:

1. **Roadmaps**: thousands of short moves of one robot, each proved clear once, from which a planner
   then chooses.
2. **Collision-free regions**: proved once, then any path inside them is clear.

## Next

- **Excel.** Many engineers calculate in spreadsheets. First a small add-in for desktop Excel that
  sends a table to `englib-check` and writes the answer beside it, for checks whose data are already
  in the sheet (crane lifts, footings, load combinations); it shows whether people want this. If
  they do, an Office Add-in, which also works on a Mac and in a browser and can be distributed in
  Microsoft's marketplace. It needs the checker as WebAssembly, which Lean does not support
  officially yet, so a trial comes first.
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
     correctly rounded in most libraries: a claim needs the library's documented error bound; for a
     library that states correct rounding, such as CORE-MATH, a named mode with the rounding error
     alone: its use on the device stays an assumption).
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
- **Neural network verification**: see [Machine learning](#machine-learning) above.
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
