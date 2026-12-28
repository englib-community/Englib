# Methods: which part of Core to build on

A new model in any field usually needs one of a few general methods that Englib already proves.
This page is for contributors. (To *use* a check, see [advanced checks](advanced-checks.md).)
Find your question below, build on the Core module it names, and copy the checker of a kind that
already uses it. Do not write a new method in a field folder: if a second field needs it, it
belongs in `Core` (see [organization.md](organization.md)).

Each module's docstring says what it proves and what it does not; the generated
[Core table](fields/core.md) lists them all, and each kind has its page in [kinds/](kinds/).

| Your question | Core module | Kinds to copy (checker in `Englib/Cert/Core/`, or in `Englib/Cert/` when a field is named) |
|---|---|---|
| Does a formula hold for every input in its range? | `Core.Formula`, `Core.Formula.Slope`, `Core.Formula.MeanValue`, `Core.Formula.Pin` | `robust` (`Formula/Robust`) |
| What heat or entropy change does a gas mixture have between two temperatures? | `Core.Gas`, `Core.Gas.Mixture` | `gas-heating` (`Gas/Mixture`) |
| How uncertain is a result computed from measured inputs (GUM)? | `Core.Formula.Uncertainty` | `measurement-uncertainty` (`Formula/Uncertainty`) |
| Does exactly one case of a table of rules apply everywhere? | `Core.Formula.CaseTable` | `formula-cases` (`Formula/Cases`) |
| Does one equation have a root in a range (and only one)? | `Core.Equations.Root`, `Core.Formula.Derivative` | `root` (`Equations/Root`) |
| Do several nonlinear equations have exactly one solution near the program's answer? | `Core.Equations.Krawczyk` | `equations` (`Equations/Systems`); a field's own equations built by the checker: `ac-power-flow` (`Electrical/Power/PowerFlow`) |
| Is a solver's answer to `K u = f` within a proved distance of the exact one? | `Core.Linear.VerifiedSolve`; large sparse symmetric `K`: `Core.Linear.SparseSolve`, `Core.Linear.SparseCheck` | `linear-system` (`Linear/System`), `sparse-system` (`Linear/SparseSystem`), `potential-network` (`Linear/PotentialNetwork`) |
| Is a plan the cheapest, within a gap? | `Core.Linear.Program` | `lp-optimal` (`Linear/Program`) |
| Can fewer part types (bolts, profiles, bar sizes) serve every use, at a proved cost? | `Core.VarietyReduction` | `variety-reduction` (`VarietyReduction`) |
| Does a model with few terms fit the data, and is none with fewer terms good enough? | `Core.SparseModel` | `sparse-model` (`SparseModel`) |
| Does every true solution of `x' = F(t, x, p)` stay near a solver's path? | `Core.ODE` and `Core.ODE.*` | `trajectory` (`ODE/Trajectory`) |
| Is a linear or polynomial system stable, with a bound on every state? | `Core.QuadForm`, `Core.Dynamics.Lyapunov.*`, `Core.Poly.Multi` | `dlti-lyapunov`, `ctlti-lyapunov`, `sos-lyapunov`, `sos-region` (`Dynamics/Lyapunov*`) |
| Can the inputs reach every state, can the sensors see it? | `Core.Dynamics.Controllability` | `controllability` (`Dynamics/Controllability`) |
| How far is a finite element solution from every exact solution? | `Core.FiniteElement.*`, `Core.Poly.*` | `bar-error`, `plate-error`, `tri-error`, `brick-error` (`FiniteElement/`) |
| Where are the natural frequencies; is one in a band? | `Core.Modes`, `Core.Modes.*` | `frequency-bands` (`Modes`), `mode-frequencies`, `buckling`, `modal-combination` (`Modes/`) |
| Does every combination of loads stay below a limit? | `Core.Structure.Envelope` | `combinations` (`Structure/Combinations`) |
| What load makes a ductile structure collapse? | `Core.Structure.LimitAnalysis` | `plastic-collapse` (`Structure/PlasticCollapse`) |
| Does a frame stand when a member is lost; does it yield before it breaks? | `Civil.Frame.Plastic`, `Civil.Frame.Ductile` | `frame-removal`, `frame-ductile` (`Civil/Frame/Robust`) |
| Does a network survive any k failed links or parts? | `Practice.FailureTolerance` | `failure-tolerance` (`Practice/FailureTolerance`) |
| Does a blackout stop after some lines are lost, with how much load shed? | `Electrical.Power.Cascade`, `Electrical.Power.DCPowerFlow` | `grid-cascade` (`Electrical/Power/Cascade`) |
| Can everyone leave a building within the time available? | `Civil.Evacuation`, `Core.FlowNetwork` | `evacuation` (`Civil/Evacuation`) |
| Do the fuses (hinges, braces, bolts, fuses) give way before every protected part? | `Core.Reliability.Hierarchy` | `capacity-design` (`Core/Reliability/Hierarchy`) |
| Do the hinges of a frame form before its protected parts fail, with demands proved from equilibrium? | `Civil.Frame.CapacityDesign`, `Core.Reliability.Hierarchy` | `frame-capacity-design` (`Civil/Frame/CapacityDesign`) |
| Do flows balance at every node of a network? | `Core.FlowNetwork`, `Core.FlowNetwork.Balance` | `flow-network-balance` (`FlowNetwork/Balance`) |
| Is the probability of a failure below a limit? | `Core.Reliability`, `Core.Reliability.*` | `fault-tree` (`Reliability/FaultTree`) |
| Does a design satisfy every check of a cited rule? | `Core.Compliance`, `Core.Country` | `design-code` (`DesignCode`) |
| Is a value read from a table or chart within bounds? | `Core.Table`, `Core.Table.*` | used inside `robust` and `root` formulas |
| Bounds for `exp`, `log`, `sin`, `cos`, `π` with exact fractions | `Core.Elementary.Exp`, `.Log`, `.Trig`, `.CosPi`, `.Sqrt` | used inside formulas; `cos (k π x)` at grid points: `cardiac-ep-convergence` (`Biomedical/CardiacEpConvergence`) |
| Does a code reach its formal order of accuracy against an exact solution? | `Core.Verification.Order` | `order-of-accuracy` (`Verification`); the checker computing the exact solution itself: `cardiac-ep-convergence` (`Biomedical/CardiacEpConvergence`) |
| How large is the discretization error of a result (grid convergence index)? | `Core.Verification.GridConvergence` | `grid-convergence` (`Verification`) |
| How far are a model's predictions from measured data (validation metric)? | `Core.Validation.AreaMetric` | `area-metric` (`Validation`) |
| What do a few tests show about every condition of use, given a trend or a greatest slope along each input? | `Core.Validation.FewTests`, `Core.Validation.FewTests.Groups` (dimensionless groups) | `few-tests-validation` (`Validation/FewTests`) |
| What can a plan of tests estimate, how precisely, and which effects does it confuse? | `Core.Experiment` | `design-of-experiments` (`Experiment`) |
| Do a few tests hold every combination of two or three options? | `Core.Experiment.Covering` | `covering-array` (`Experiment/Covering`) |
| How far is a plan of tests from the best one for a linear model? Is a polynomial not negative on a box (no Gram matrix needed)? | `Core.Experiment.Optimal` | `optimal-design` (`Experiment/Optimal`) |
| Is a model's error, seen through one experiment, within a bound (ASME V&V 20)? | `Core.Validation.Comparison` | `validation-comparison` (`Validation`) |
| Does a neural network keep its outputs within bounds over a box of inputs? | `Core.NeuralNet` | `relu-bounds` (`NeuralNet`) |
| Lower bounds of many linear forms in values that a calculation without loops gives, each between two linear forms of earlier ones? | `Core.NeuralNet.Sweep`, on packed integers (`Core.Lanes`) | `net-graph-proof` (`NeuralNet/GraphFast`), `relu-proof` (`NeuralNet/ReluGraph`) |
| Something computed from each of many parts of the data, most of them equal? | `Core.Share`: a map that computes and keeps equal results once | the rows of a convolution (`NeuralNet/GraphFast`) |
| What does a random forest or a boosted tree model do over a box of inputs (bounds, winners, trends)? | `Core.TreeEnsemble` | `tree-ensemble-proof` (`TreeEnsemble`) |
| Can contact forces with dry friction hold rigid bodies at rest under a range of loads, or can none? | `Mechanical.Contact.Friction` | `friction-contact` (`Mechanical/Contact/Friction`) |
| Does a ductile structure settle into an elastic answer under loads that vary again and again? | `Core.Structure.Shakedown` | `shakedown` (`Structure/Shakedown`) |
| Does a vibration stay within limits at every frequency of a band, not only at sampled ones? | `Mechanical.Vibration.Response` | `frequency-response` (`Mechanical/Vibration/Response`) |
| Where can a pair of matrices `K φ = λ N φ` have critical values, with none missed, also for a range of `K`? | `Core.Modes.Pencil` | `critical-speeds` (`Mechanical/Rotor/CriticalSpeed`) |
| How does the solution of equations move with a parameter: one continuous branch, never singular? | `Core.Equations.Tube` | `linkage` (`Mechanical/Linkage`) |
| How large do quantities get that depend on a parameter, also through linear equations? | `Core.Poly.Track` (polynomials with an error, in whole numbers) | `linkage-forces` (`Mechanical/Linkage/Force`) |
| How far is a tool or any moving point from solid parts, at every point of its path, without comparing every pair? | `Core.Clearance` (a segment, a box or a circular arc against prisms in a tree of boxes) | `cnc-program` (`Manufacturing/CncProgram`) |
| Do the stresses of a finite element result meet a strength criterion, for every combination of the load cases? | `Mechanical.Strength.StressField` | `stress-field` (`Mechanical/Strength/StressField`) |
| How much damage does a measured history of loads do (rainflow count, S–N curve)? | `Materials.Rainflow`, `Materials.FatigueHistory` | `fatigue-history` (`Materials/FatigueHistory`) |
| How long does something that grows by a rate law need to pass a limit, for every value of its inputs? | `Materials.CrackGrowth` | `crack-growth` (`Materials/CrackGrowth`) |
