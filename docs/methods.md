# Methods: which part of Core to build on

A new model in any field usually needs one of a few general methods that Englib already proves.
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
| Is a model's error, seen through one experiment, within a bound (ASME V&V 20)? | `Core.Validation.Comparison` | `validation-comparison` (`Validation`) |
| Does a neural network keep its outputs within bounds over a box of inputs? | `Core.NeuralNet` | `relu-bounds` (`NeuralNet`) |
| Has the data of a model in service changed? Is an input unusual? | `Core.Statistics.ShiftMonitor`, `Core.Statistics.ConformalGroups` | `conformal-shift-monitor` (`Statistics/ShiftMonitor`), `conformal-alarm` (`Statistics/ConformalGroups`) |
| Does a model keep a promise for each class or region, or on an expected loss? | `Core.Statistics.ConformalGroups`, `Core.Statistics.RiskControl` (common step: `Core.Statistics.Exchangeable`) | `conformal-groups` (`Statistics/ConformalGroups`), `conformal-risk-control` (`Statistics/RiskControl`) |
| What is the rank of each item of a long log among the earlier ones? | `Core.RankTree` | `conformal-shift-monitor` (`Statistics/ShiftMonitor`) |
| Is each element of a simulation effort as mature as the project requires? | `Core.Credibility` | `pcmm`, `nasa-credibility` (`Credibility`) |
| Water and steam properties, boilers and turbines | `Core.Water`, `Core.Water.*` | `water`, `wet-steam`, `boiler`, `turbine` (`Water*`); a whole cycle: `rankine-cycle` (`Mechanical/Thermal/Rankine`) |
| May the model be used at this point? | `Core.Validity` | (a proof obligation of every validated model) |

To start a new kind from an existing one, run `python3 scripts/new_kind.py <existing-kind>
<new-kind> <Field.Module>`: it copies the checker section, schema, page, producer and examples
under the new names, for you to edit.
