# Long-term plan: 2027 to 2032

The [roadmap](roadmap.md) says what comes next. This page looks further: what Englib must become to be
the library that engineers of several fields reach for when a result has to be **verified** (the equations
are solved right) and **validated** (they are the right equations for the real thing). It was written on
2026-12-31, from the state of the library at version 0.9.9 and from the research listed in
[Sources](#sources). Robotics and machine learning get the most detail, because the need is growing fastest
there and the methods are the least settled.

The years are an order of work, not a promise. Each step names what is delivered and how we will know that
it works. A step that depends on a published rule (a standard, a regulation) waits for a review by a
qualified person, as everywhere in Englib.

[What "the best" means](#what-the-best-means) · [Where the research stands](#where-the-research-stands) ·
[What does not change](#what-does-not-change) · [The plan by year](#the-plan-by-year) ·
[Robotics](#robotics-the-steps) · [Machine learning](#machine-learning-the-steps) ·
[Simulation](#simulation-results-the-steps) · [Foundations](#foundations-the-steps) ·
[Standards](#standards-and-assurance-the-steps) · [Community](#community-and-research-the-steps) ·
[Risks](#risks) · [Measures](#measures) · [Sources](#sources)

## What "the best" means

Six properties, each of which can be measured. The plan is judged by them, and not by the number of kinds.

1. **Certain.** Every accepted claim rests on a theorem that Lean has verified, with exact numbers. The
   solver, the planner, the verifier and the training program are never trusted.
2. **About the real question.** A certificate states what the engineer needs: the error of *this*
   prediction, the safety of *this* motion, the behaviour of the network *as it runs*. The gap between the
   statement and the real thing is listed in the verdict ("evidence still needed"), and shrinks over time.
3. **At real sizes.** Meshes of millions of elements, networks of millions of neurons, plans of thousands
   of steps, logs of hours. Near-linear time, low memory, a small program.
4. **Easy to connect.** Reads the files that tools already write. One line in a test suite, in every
   common language.
5. **Usable as evidence.** A verdict can go into a safety case, a design review or a paper, with a record
   of what was checked, by which version, against which source.
6. **Shared.** Definitions agree with the other Lean libraries (Mathlib, Physlib, the control and
   machine-learning libraries). Benchmarks are public. Others can add a field without asking.

## Where the research stands

A short map of each area in December 2026: what is established, what is open, and what it means for
Englib. The sources are numbered at the end of the page.

### Simulation results

- **Established.** Code and solution verification by manufactured solutions and grid studies; validation
  metrics and credibility frameworks (the ASME VVUQ series, NASA-STD-7009). A posteriori error bounds with
  no unknown constant (equilibrated fluxes) have been known since Prager and Synge, but are rarely used in
  practice because they need a second field that solvers do not write.
- **Moving.** Guaranteed error bounds for solutions computed by neural networks, with no knowledge of how
  the network was trained [S1, S2, S3]. Proof assistants now hold the theory of elliptic equations and of
  Taylor models for differential equations [S4].
- **Open.** Bounds at industrial size, for nonlinear and time-dependent problems, with contact and
  plasticity; validation with few tests; digital twins that are validated again while in service. A
  2026 report of NIST names AI models and digital twins among the challenges ahead for uncertainty
  quantification [S5].
- **For Englib.** This is where it is already ahead: a proved range for a number from a solver's file
  (`prediction`, `tri-error`, `tet-error`), and a public benchmark where a grid study accepts wrong results
  that Englib proves wrong. The work is size, physics and file formats.

### Dynamics, control and hybrid systems

- **Established.** Lyapunov and barrier functions found by convex optimisation; reachability tools compared
  each year in a friendly competition; hybrid programs proved in differential dynamic logic, with monitors
  that carry the proof to run time.
- **Moving.** Proofs *about the tools' answers*: a proof-checking method for reachability by Taylor models
  found soundness errors in two existing implementations [S6]; reachable sets of zonotopes turned into
  proof certificates [S7]. Machine-checked control theory in Lean (stability with filters, small gain;
  system identification) [S8, S9].
- **Open.** A common, exact certificate format for reachable sets and barrier functions that any tool can
  write; nonlinear systems of more than a few states; contact.
- **For Englib.** Its Lyapunov, sum-of-squares, barrier and invariant-set certificates are this pattern. Reachable
  sets and barrier functions are the missing kinds; the format should be proposed to the competition's
  tools.

### Robotics

- **Established.** A structured survey of formal methods for autonomous robots (2007 to 2024) finds model
  checking most used, a rise of formal synthesis and of probabilistic verification, and learning-based
  parts as the main open problem [S10]. Motion plans can carry certificates: collision-free regions of
  configuration space proved by sums of squares, and polynomial trajectories certified in about a second
  [S11, S12]. A simpler way became practical in 2026: the clearance at some times and a bound of the
  motion between them, halving the time only where this is not enough [S40, S41].
- **Moving.** Learned certificates (neural Lyapunov, barrier and contraction functions) checked after
  training [S13, S14]; shields and runtime assurance, where an unverified controller is overridden when a
  proved monitor says so [S15, S16]; conformal prediction for perception and prediction errors inside a
  planner, with a stated probability [S17, S18]; contact-rich manipulation with guarantees on the true
  hybrid dynamics [S19]; closed loops with neural controllers (five tools on twelve problems in the 2025
  competition) [S20]; certificates for probabilistic model checking with a checker verified in a proof
  assistant [S21].
- **Open.** Robot foundation models (vision, language and action): today only benchmarks, runtime layers
  and statistical calibration, no formal guarantee [S22, S23, S24]. Legged and humanoid robots: the first
  safety standard for dynamically stable industrial robots is a committee draft [S25]. The link from a
  proof about a model to the real robot.
- **For Englib.** Almost every result above is an *answer with a witness*: a region with multipliers, a
  trajectory with polynomials, a function with a bound, a sample with a quantile. None has a small,
  proved, exact checker that an integrator can run. That is Englib's place: not to plan or learn, but to
  check what planners and learners give.

### Machine learning

- **Established.** Verification of networks of moderate size with linear relaxations and branching, the
  yearly competition with common formats (ONNX, VNN-LIB) [S26]. Exact confidence bounds and conformal
  prediction for claims on data.
- **Moving.** Verifiers that write proofs: one emits a standard proof format of solvers, another has its
  certificates checked inside a theorem prover, and rational certificates checked in exact arithmetic are
  proposed [S27, S28, S29]. The competition found that a counterexample valid on one machine may not be
  one on another, and now reports with and without a tolerance [S26]: floating point is part of the
  question. Verification of attention is at an early stage [S30]; certified accuracy varies strongly with
  the random seed of training, and is often reported without confidence intervals [S31].
- **Open.** Large models; properties that are not boxes of inputs (meaning, physical change of a scene);
  what training did; the whole system around the model.
- **For Englib.** It already proves claims with rounding, in integers, on ONNX files with VNN-LIB, and on
  data. Next: a common proof format with the verifiers, the system level, and statistical claims done
  right (seeds, intervals, shift).

### Rules and standards

Named here to say where evidence is asked for. No requirement is copied; mappings wait for review.

- **Robots.** ISO 10218-1 and -2 (third edition, 2025) now hold the requirements for collaborative
  applications that were in a technical specification [S32]. ISO/CD 25785-1 for dynamically stable
  industrial robots is in draft [S25].
- **Machine learning in products.** ISO/PAS 8800:2024 for road vehicles [S33]; ISO/IEC TR 5469:2024 on
  functional safety and AI [S34]; the EASA concept paper, issue 2 (2024), with its "learning assurance"
  [S35]; the joint EUROCAE and SAE standard ED-324 / ARP6983 for machine learning in aeronautics, in
  draft with a target date at the end of 2026, first for frozen models from supervised learning [S36].
- **For Englib.** These documents ask for evidence of data, of generalisation, of robustness and of the
  implementation. Each kind of certificate should say which of these it can support, clause by clause,
  after review. The qualification kit of the checker itself comes first.

### Proofs written with machines

Coding agents now write long Lean developments: a graduate textbook of more than 500 pages was formalised
in about a week by many agents on a shared repository, and its authors name coordination on one codebase as
the open problem [S37]. Whole-proof agents with compiler feedback lead the benchmarks [S38]. For Englib
this changes the cost of proofs, not the cost of *statements*: a correct proof of the wrong statement is
worthless, and long runs drift from the intended theorem [S39]. So the scarce work is review of
statements against sources, and the plan gives it a record of its own.

## What does not change

- No unproved statement, three standard axioms, exact numbers, a soundness theorem for every check.
- The producer is never trusted, and that includes importers, planners, verifiers and AI models.
- A model that was validated refuses use outside its range.
- A rule of a standard is data with issuer, edition and clause, reviewed before release; a released law
  never changes.
- The checker stays light: no all-pairs loops, run-time code on `Init` and `Std`, time, size and memory
  measured at each release.
- Never a claim that a real structure, robot or device is safe.

## The plan by year

Three horizons. Inside each, the tracks run side by side; the sections below give their steps.

| | 2027: depth | 2028 to 2029: systems | 2030 to 2032: practice |
|---|---|---|---|
| **Simulation** | 3D parts from real solver files: elasticity, heat over time, stresses in a region; meshes of a million elements | nonlinear materials, contact, fluids at low speed; coupled problems; reduced models with a proved error | one prediction certificate for a whole product model; models validated again in service |
| **Dynamics and control** | reachable sets and barrier functions; recorded signals against timed requirements | hybrid systems with contact; contracts between components | proofs carried from model to code to the deployed controller |
| **Robotics** | kinematics, workspace and collision certificates; trajectories within limits; speed and separation | planners' and learned certificates; shields; legged balance; probabilistic claims | whole-robot cases: perception, plan, control, monitor in one argument |
| **Machine learning** | proof formats shared with verifiers; system-level claims; statistics done right | training evidence; learned models of physics; perception properties | large models through monitors and contracts; fleets in service |
| **Foundations** | units in certificates; floating point (core); binary certificate files; streaming | full floating point; a certificate language for user-defined checks | a stable 2.0 format with long-term support |
| **Standards** | qualification kit complete; review records; first mappings reviewed | certified use in two regulated projects; mappings for robots and for ML | recognised as a means of evidence by at least one body |
| **Community** | benchmark suite; three case studies; paper | partner libraries share definitions; a governance board | independent maintainers per field |

## Robotics: the steps

Field: ANZSRC 4007 (control engineering, mechatronics and robotics), folder `Englib/Control/` for what is
specific to robots, `Core` for geometry and dynamics that other fields share. Today Englib has linkages
with forces and tolerances, motion profiles and trajectories, clashes of boxes, Lyapunov and
sum-of-squares certificates, closed loops with neural controllers, programs of machine tools, and
conformal monitors. Since January 2027 it also has the robot as a chain of bodies in space, and their
clearance over a motion (`robot-clearance`), and a test of their inertias (`robot-inertia`).

**R1 to R8: 2027 (geometry and motion)**

- **R1. Rigid motions, exactly.** Rotations as rational matrices and unit quaternions with exact checks
  (`RᵀR = I`, determinant 1); poses, twists and wrenches; composition proved. Angles enter as pairs
  (cosine, sine) or half-angle tangents, so that no trigonometry is trusted. *Done when* the frames of a
  six-axis arm from a URDF file are reproduced exactly from joint values given as half-angle tangents.
- **R2. Forward kinematics certificate** (`robot-pose`). Given a chain (URDF or Denavit–Hartenberg
  parameters, read by an untrusted importer), joint values and a claimed pose with a tolerance: proved
  position and orientation error. With interval joint values: a proved box that holds the tool for every
  joint value in the interval (for encoders, backlash and calibration error).
- **R3. Inverse kinematics is a claim about forward kinematics.** A solution from any solver is checked
  with R2; "no solution in this box of joints" is proved by interval subdivision given as a tree.
- **R4. Joint limits along a trajectory** (`robot-trajectory`). Polynomial or spline joint trajectories:
  position, speed, acceleration, jerk and torque (R6) within limits at **every** time, by Bernstein
  coefficients or sums of squares, not at samples. Extends `trajectory` and `motion-profile`.
  Done for speeds and accelerations of joints and for the speed of points of the tool (`robot-speed`).
- **R5. Collision-free motion** (`robot-clearance`). First version done: bodies as convex hulls with a
  radius (capsules, boxes), on any tree of turning and sliding joints, with polynomial joint paths. The
  checker places the bodies at the middle of each part of the motion, bounds how far they can go during
  the part, and needs a plane between them [S40]. It proves the clearance at every time, for every motion within
  the errors of the joints, also for several robots and moving obstacles. Next: planes
  that are polynomial in time, with multipliers [S12], where bodies pass very near each other;
  then whole regions of configuration space with their
  certificates [S11]: a path that stays inside certified regions is collision-free without a new proof.
  Uses the grid of `Core.FiniteElement.TetCover` to compare only near bodies.
- **R6. Rigid-body dynamics.** First step done (`robot-inertia`): a real body can have the mass and
  inertia of each link, proved in both directions [S42]. Torques along a path done
  (`robot-torque`): each link as seven masses with the same mass, centre and inertia, the principle of
  d'Alembert, and the balance of energy proved. Next: friction and the inertia of motors and gears; mass
  matrices proved positive definite; one pass over the joints for all torques, which is faster.
- **R7. Speed and separation.** The distance kept from a person given speeds, stopping time and stopping
  distance, with measurement uncertainty: a kinematic theorem with every input named. The formula of a
  standard is added only as cited data after review; until then the kind states the physics only.
  First version done (`robot-separation`), with fields in steps.
- **R8. Stopping.** From a certified trajectory and the brake model: a proved stopping time and distance
  for every state on the trajectory, for use in R7.

**R9 to R17: 2028 to 2029 (planning, learning, contact)**

- **R9. Plans from samplers.** A roadmap or tree from a sampling planner: each edge with its R5
  certificate, the graph with a reachability proof (`Core.Graph`). Batches of thousands of edges, checked
  in parallel.
- **R10. Timed requirements on logs** (`signal-requirement`). Signal temporal logic with exact robust
  semantics, on recorded runs and on certified trajectories: "within 2 s of a stop request the speed is
  below 0.1 m/s". Sampled logs get an explicit bound between samples from a Lipschitz constant, or the
  verdict says that only the samples were checked.
- **R11. Barrier and reach-avoid certificates.** Polynomial barrier functions with sum-of-squares
  multipliers; learned (neural) ones through the network kinds: the checker proves the three conditions
  on the stated set with the network's exact arithmetic [S13, S14]. Stochastic versions with a
  supermartingale and a proved probability bound.
- **R12. Reachable sets from tools.** A neutral format for flowpipes (boxes, zonotopes, Taylor models with
  remainders) written by reachability tools; the checker proves each step by interval enclosure of the
  vector field [S6, S7]. Proposed to the tools of the competition; success is two tools writing it.
- **R13. Shields and runtime assurance.** A monitor condition and a fallback controller with a proof that
  switching keeps an invariant set, including the delay and the sensor error [S15, S16]. The checker
  proves the invariant; the generated monitor is a small arithmetic test whose exact semantics is in the
  certificate.
- **R14. Contact.** Complementarity conditions checked exactly on a claimed contact state (forces in the
  friction cone, no penetration, no pull); quasi-static grasp and stability of a held object; legged
  balance as a centre of pressure inside the support polygon along a gait, with margins [S19].
- **R15. Probabilistic claims.** Markov chains and decision processes with fixed-point certificates for
  reachability probabilities and expected rewards, in exact fractions [S21]: mission success, expected
  energy, probability of reaching a hazard under a stated fault model.
- **R16. Perception in the loop.** Conformal bounds on the error of a perception or prediction module
  (already in Englib) composed with R5 and R11: a plan safe with probability at least `1 − δ` under an
  exchangeability assumption that the verdict states [S17, S18].
- **R17. Calibration and identification.** Kinematic calibration as a least-squares certificate with a
  proved residual and a proved bound on the pose error over the workspace; identified dynamic parameters
  with physical consistency [S9].

**R18 to R22: 2030 to 2032 (whole robots)**

- **R18. Contracts between components.** Assume–guarantee statements for perception, planning, control and
  monitoring, with a proof that the contracts compose to the system claim. Each contract is discharged by
  a certificate of the kinds above.
- **R19. Learned policies.** Policies as networks, checked in closed loop with R11 to R13; large policies
  (vision, language and action) only through a shield and a monitor with statistical evidence, and the
  verdict says so [S22, S23, S24].
- **R20. Multi-robot.** Separation in shared space, deadlock freedom of traffic rules, formation keeping
  (string stability).
- **R21. From model to robot.** Validation of the robot model with few tests (the methods of
  [research-vv.md](research-vv.md)): ranges of validity for friction, compliance and payload, and refusal
  outside them.
- **R22. A robot case.** One public robot cell with every claim certified from files of ordinary tools
  (description, plan, controller, logs), and the list of what remains for people to judge.

## Machine learning: the steps

The [machine-learning guide](machine-learning.md) lists what exists (bounds, proofs with case splits,
rounding, integers, ONNX and VNN-LIB, statistics, monitors). The steps below follow the five kinds of
claim of the roadmap.

**M1 to M9: 2027**

- **M1. One proof format with the verifiers.** A neutral certificate for "this property holds": case tree,
  bounds, dual multipliers. Importers from the proof outputs of verifiers that write them [S27, S28, S29].
  *Done when* proofs from two independent verifiers are checked without change to them.
- **M2. The competition, each year.** Every instance of a suitable size answered and *proved*, with the
  time and the size of the proof published; counterexamples checked in the stated arithmetic, which
  settles the question of tolerance [S26].
- **M3. Size.** Packed integers for all layers, sparse convolutions, proofs stored as binary files; target
  ten times the present size (100 000 ReLUs) on one machine.
- **M4. Attention.** Tighter sound bounds for products and softmax; a block of several heads and layers;
  a text classifier under word substitution [S30].
- **M5. Robustness by construction.** Networks with a proved Lipschitz constant, with rounding; orthogonal
  layers checked exactly; then semidefinite bounds as dual certificates.
- **M6. Statistics done right.** Certified accuracy reported over seeds with exact confidence intervals
  [S31]; tests chosen before the data are seen (a record with a hash); corrections for several
  comparisons; tolerance intervals for regression errors.
- **M7. Shift and monitoring.** Detectors of change in level, spread and several scores at once, with
  proved false-alarm rates; conformal bounds under a bounded shift.
- **M8. Data evidence.** Disjoint training, calibration and test sets by hashes; coverage of an operating
  domain described as a set of ranges (each cell of a design has data); label agreement between
  annotators with exact intervals.
- **M9. Implementation.** The network as deployed: the common integer runtimes on Arm; fused operations;
  generated C code compared with the model for every input of a set.

**M10 to M17: 2028 to 2029**

- **M10. Training steps.** A recorded step is the stated one (gradient by the chain rule, optimiser
  update), first exactly, then with rounding; shared definitions with the Lean libraries for learning.
- **M11. Certified training carried to the end.** Interval and slope bounds used in the loss are
  recomputed and proved at the end; the proved accuracy is the reported one.
- **M12. What one example can change.** Bounds for privacy accounting and for removal of data.
- **M13. Learned models of physics.** A network that approximates the solution of an equation gets the
  same proved error bound as a finite element solution, from its residual and a balanced flux
  [S1, S2, S3]; surrogate models and neural operators over a range of parameters, with a bound that holds
  for every parameter in the range.
- **M14. Perception properties.** Brightness, contrast, blur, rotation and shift as sets of images with
  sound enclosures; detectors (boxes, scores, non-maximum suppression) with claims on the final output.
- **M15. Equivalence.** Networks of different shapes: pruning, distillation, exporter rewrites, proved
  equal or within a bound on a set.
- **M16. Trees, kernels and classical models.** Gradient-boosted trees at production size; Gaussian
  processes with proved posterior bounds on a grid; linear models with exact intervals.
- **M17. Reinforcement learning.** Value-function certificates (Bellman inequalities) for finite models;
  policies in closed loop with the robotics steps.

**M18 to M22: 2030 to 2032**

- **M18. Large models, honestly.** No proof about the whole model is expected. Claims go through
  interfaces: a verified output filter, a contract on a structured output (a plan is checked by R4 to
  R11; a calculation is checked by the kind of its field), and statistical evidence with stated
  assumptions.
- **M19. Models that write certificates.** An AI model that produces an engineering result also produces
  its Englib certificate; the benchmark of right and wrong solver results includes solvers written by
  such models.
- **M20. Assurance cases for learning.** The evidence of M1 to M17 placed against the objectives of the
  documents in [Rules and standards](#rules-and-standards), clause by clause, each mapping reviewed.
- **M21. Fleets.** Evidence that stays valid in service: monitors with proved rates, updates of the model
  with a proved bound on the change, and a record that links each verdict to the deployed binary.
- **M22. Explanations with a proof.** Sufficient reasons for a decision (a set of inputs that fixes the
  output) proved by the verification kinds.

## Simulation results: the steps

**S-1 to S-8: 2027**

- **S-1. Elasticity on tetrahedra** (done: `elastic-tet-error`), with the importers of meshes (`.inp`, `.vtu`) and result files.
- **S-2. Heat lost to the air** (convection; done: `exchange` in `tet-error`), and heat over time with a
  bound at every time (done: `tet-heat-error`; next: a bound that does not grow over long times).
- **S-3. Stresses over a small region**: a proved range for the average stress where it matters.
- **S-4. Higher-order elements and curved boundaries**: the difference between the mesh and the drawing as
  a stated geometric error.
- **S-5. A million elements.** Binary certificate files, streaming, checks per element in parallel, memory
  near the size of the file.
- **S-6. The flux computed for the user.** Local problems on patches, so that a solver file with only the
  displacements is enough, at a cost close to the solve.
- **S-7. Result files of open solvers** read without change (CalculiX: done for `.frd` and `.dat`; FEniCS, and the VTK family); a
  refusal for what the reader is not sure of.
- **S-8. The benchmark grows**: plates, 3D parts, vibration, with planted and with natural mistakes.

**S-9 to S-15: 2028 to 2029**

- **S-9. Nonlinear materials** (monotone laws on triangles done: `nonlinear-tri-error`;
  a conductivity that depends on the temperature done: `nonlinear-tet-error`), plasticity: collapse loads in plane
  strain with both bounds done (`plane-collapse`); friction (Mohr–Coulomb) too; next
  three dimensions.
- **S-10. Contact** with complementarity checked exactly (shared with R14).
- **S-11. Eigenvalues with two-sided bounds** on real meshes (vibration, buckling).
- **S-12. Flow at low speed** (Stokes) and diffusion with convection, with a balanced flux.
- **S-13. Reduced models**: a proved error of the reduced solution for every parameter of a range.
- **S-14. Validation with few tests**, in the agreed order: bounds from physics, intervals, then
  statistics, each with its assumption shown.
- **S-15. Uncertainty carried through**: probability boxes, Monte Carlo with a confidence bound,
  sensitivity indices of polynomial models.

**S-16 to S-18: 2030 to 2032**

- **S-16. Coupled problems** (heat and stress, fluid and structure) with one total bound.
- **S-17. A product model**: one `prediction` for an assembly, with the model form error from tests of
  parts.
- **S-18. Models in service**: validation repeated as data arrive, with a proved rule for when the model
  must be withdrawn.

## Foundations: the steps

- **F1. Units in certificates** (2027): every number with its unit, converted and checked by the checker;
  exact factors, each cited; shared with Physlib.
- **F2. Floating point** (2027 to 2029): every operation and rounding direction of IEEE 754; error-free
  transformations; bounds for loops of linear algebra; a link to compiled code. A shared theory with the
  other Lean libraries rather than a new one.
- **F3. The format.** A version field, binary arrays, streaming, signatures of who produced a
  certificate, and a rule for what a new version may change. 2.0 when the fields above are stable.
- **F4. A language for checks** (2028): users state a check as formulas with ranges; the checker proves it
  with intervals. For rules of a company that will never be in the library.
- **F5. The checker.** Time, size and memory budgets per kind, measured in CI; a second, independent
  implementation of the hot paths compared on every example; reproducible builds.
- **F6. Kernel-level replay** for any certificate: a generated Lean file that the kernel checks, for cases
  where the compiler must not be trusted.
- **F7. Proof formats of other tools**: integer programs (VIPR), semidefinite and cone programs, solvers of
  logic, reachability (R12), probabilistic model checking (R15).
- **F8. Uniform coverage of the fields**: the rounds already agreed, then depth in each field chosen with
  an engineer of that field.

## Standards and assurance: the steps

- **A1. Qualification kit** (2027): requirements of the checker, tests traced to them (`trace-matrix`),
  structural coverage, known problems, a manual for use as a verification tool.
- **A2. Review records**: for each kind, who compared the statement with which public source, and when.
  A kind without a record says so in its verdict.
- **A3. Evidence maps** (from 2028): which objective of which document a kind can support, as data with
  issuer, edition and clause, each reviewed. First the documents on simulation credibility, then robots
  and machine learning.
- **A4. Safety numbers**: probability of failure of redundant architectures, from cited and reviewed
  formulas.
- **A5. Assurance cases** that the checker reads: every leaf is a verdict or a named piece of evidence
  from people; the structure is checked for gaps.
- **A6. Two regulated projects** use verdicts as evidence, and say publicly what was accepted and what was
  not.

## Community and research: the steps

- **C1. Case studies** with engineers outside the project: three by the end of 2027, one of them a robot.
- **C2. Papers**: the system paper ([`docs/paper`](paper/englib.tex)); the error-bound benchmark; the
  checker for neural networks; the robot certificates. Each with its artefact.
- **C3. Shared definitions**: control (stability, small gain) [S8], units (Physlib), learning. Upstream
  what is general.
- **C4. Proofs with AI assistance**: agents may write proofs; a person reviews each new statement against
  its source (A2). Statements are kept short so that this is possible.
- **C5. Teaching**: a course unit per field built on the examples; the checker in student projects.
- **C6. Governance**: maintainers per field, a written rule for releases and for withdrawing a faulty
  kind, and a public list of faults found.

## Risks

- **The statement is wrong.** The largest risk at any size. Answer: short statements, review records (A2),
  examples that must fail, benchmarks with known answers.
- **Size.** Exact arithmetic is slow. Answer: integers, rounding to short fractions on the safe side,
  parallel checks, measured budgets; where a proof cannot scale, a narrower claim that can.
- **Formats nobody writes.** Answer: read what tools already write; propose a format only together with
  two tools.
- **Standards move.** Answer: rules as versioned data; mappings only after review; never from memory.
- **Too broad.** Answer: the six properties above decide; breadth follows case studies, not the reverse.
- **False comfort.** A proved range for a model is not a safe machine. Every verdict keeps its list of
  evidence still needed.

## Measures

| Measure | End of 2027 | End of 2029 | End of 2032 |
|---|---|---|---|
| Largest mesh proved in a minute on one machine | 1 million tetrahedra | 10 million, nonlinear | assemblies |
| Largest network proved (ReLUs) | 100 000 | 1 million | by contract, any size |
| Independent tools that write a certificate Englib checks | 5 | 15 | 30 |
| Benchmark problems with right and wrong results | 10 | 40 | 100 |
| Kinds with a review record | all new ones | all | all |
| Case studies published | 3 | 8 | 20 |
| Checker size | at most 25 MB | at most 25 MB | at most 25 MB |
| Wrong acceptances found after release | each listed and fixed | each listed and fixed | each listed and fixed |

## Sources

Read as abstracts and summaries found on 2026-12-31, unless a document of the repository says more. An
arXiv number is a preprint: its claims are the authors'.

- [S1] A posteriori certification for neural network approximations to PDEs:
  <https://arxiv.org/abs/2502.20336>
- [S2] Verification algorithms for neural-network-based PDE solvers: <https://arxiv.org/abs/2509.26122>
- [S3] Rigorous a posteriori error bounds for PINNs: <https://arxiv.org/abs/2210.03426>; neural functional
  a posteriori error estimates: <https://arxiv.org/abs/2402.05585>
- [S4] A Coq formalization of Taylor models and power series for ordinary differential equations (ITP
  2024): <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.30>
- [S5] NIST, uncertainty quantification in modeling and simulation (2026):
  <https://nvlpubs.nist.gov/nistpubs/ams/NIST.AMS.100-85.pdf>; ASME VVUQ standards:
  <https://www.asme.org/codes-standards/vvuq-standards>
- [S6] Proof checking continuous reachability: <https://arxiv.org/abs/2611.25303>
- [S7] From zonotopes to proof certificates: <https://arxiv.org/abs/2509.20301>
- [S8] Foundations of machine-checked control theory in Lean: <https://arxiv.org/abs/2607.19727>
- [S9] Lean for system identification: <https://arxiv.org/abs/2611.18220>
- [S10] Revisiting formal methods for autonomous robots, a structured survey:
  <https://arxiv.org/abs/2509.20488>; the earlier survey: <https://arxiv.org/abs/1807.00048>
- [S11] Certified polyhedral decompositions of collision-free configuration space:
  <https://arxiv.org/abs/2302.12219>
- [S12] Certifying bimanual RRT motion plans in a second: <https://arxiv.org/abs/2310.16603>
- [S13] Safe control with learned certificates, a survey: <https://arxiv.org/abs/2202.11762>
- [S14] Formal certificate synthesis for dynamical models: <https://arxiv.org/abs/2311.09793>; a framework
  with solver-checked certificates: <https://arxiv.org/abs/2309.06090>
- [S15] Adaptive shielding via parametric safety proofs: <https://arxiv.org/abs/2502.18879>
- [S16] Runtime safety verification of a neural-network-controlled robot:
  <https://arxiv.org/abs/2408.08592>
- [S17] Formal verification and control with conformal prediction: <https://arxiv.org/abs/2409.00536>
- [S18] Safe planning with robust conformal prediction under shift: <https://arxiv.org/abs/2602.12616>;
  time-aware motion planning with conformal prediction: <https://arxiv.org/abs/2511.18170>
- [S19] Certified contact-rich manipulation: <https://arxiv.org/abs/2602.09368>; reach-avoid certificates
  for contact-based stochastic hybrid systems: <https://arxiv.org/abs/2610.17308>
- [S20] ARCH-COMP25 category report, AI and neural network control systems (EPiC Series in Computing
  108, pages 71 to 121): <https://easychair.org/publications/paper/Gc39>
- [S21] Fixed point certificates for reachability and expected rewards in Markov decision processes
  (TACAS 2025): <https://arxiv.org/abs/2501.11467>
- [S22] A safety-evaluation framework for vision-language-action benchmarks:
  <https://arxiv.org/abs/2606.00773>
- [S23] Conformal risk control for sampled actions of such models: <https://arxiv.org/abs/2605.30660>
- [S24] Verifiable foundation models for robot safety: <https://arxiv.org/abs/2606.23754>; a safety
  constraint layer: <https://arxiv.org/abs/2512.11891>
- [S25] ISO/CD 25785-1, dynamically stable industrial mobile robots (committee draft):
  <https://www.iso.org/standard/91469.html>
- [S26] The 6th International Verification of Neural Networks Competition (2025):
  <https://arxiv.org/abs/2512.19007>; the first three years: <https://arxiv.org/abs/2301.05815>
- [S27] A verifier that emits proofs in a standard format of solvers: <https://arxiv.org/abs/2503.12083>
- [S28] A certified proof checker for neural network verification in a theorem prover (ITP 2025):
  <https://arxiv.org/abs/2405.10611>
- [S29] Rational certificates for hybrid neural network verification: <https://arxiv.org/abs/2512.24379>
- [S30] Robustness verification for transformers: <https://arxiv.org/abs/2002.06622>; 2026 preprints on
  attention and on decoder-only models: <https://arxiv.org/abs/2605.10974>,
  <https://arxiv.org/abs/2605.14294>
- [S31] Variance of certified robustness over training seeds: <https://arxiv.org/abs/2601.13303>
- [S32] ISO 10218-1:2025, robotics, safety requirements, part 1:
  <https://www.iso.org/standard/73933.html>
- [S33] ISO/PAS 8800:2024, road vehicles, safety and artificial intelligence:
  <https://www.iso.org/standard/83303.html>
- [S34] ISO/IEC TR 5469:2024, functional safety and AI systems: <https://www.iso.org/standard/81283.html>
- [S35] EASA Artificial Intelligence Concept Paper, issue 2:
  <https://www.easa.europa.eu/en/document-library/general-publications/easa-artificial-intelligence-concept-paper-issue-2>
- [S36] EUROCAE working group 114 (ED-324 / ARP6983): <https://www.eurocae.net/working-group/wg-114>
- [S37] Formalisation of a graduate textbook by many agents: <https://arxiv.org/abs/2604.03071>
- [S38] An open agentic system for Lean: <https://arxiv.org/abs/2601.14027>; a minimal agent baseline:
  <https://arxiv.org/abs/2602.24273>
- [S39] Agents for long Lean developments (2026 preprints): <https://arxiv.org/abs/2606.05400>,
  <https://arxiv.org/abs/2606.03303>
- [S40] Lazy adaptive reachability certification of robot manipulator trajectories:
  <https://arxiv.org/abs/2608.29767>
- [S41] Sampling-based certified planning with graphs of convex sets: <https://arxiv.org/abs/2608.29770>
- [S42] Linear matrix inequalities for physically consistent inertial parameter identification:
  <https://arxiv.org/abs/1701.04395>; an audit of identified parameters for a low-cost arm:
  <https://arxiv.org/abs/2605.15949>
