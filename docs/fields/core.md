# Core

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Core.Accumulation` | errors accumulated by repeated computations (loops, recursions, time steps) | bound over a horizon and for ever, from the amplification and the error per step |
| `Core.Bounds` | `Pos`, `NonNeg`, `InRange`, `PosUnit` | closure of positivity, unit conversion round trip |
| `Core.Calculus` | functions with the same derivative | same derivative and start, so equal |
| `Core.Catalog` | catalogs of standard parts (named items, version, source) | **a part found by name is in the catalog** |
| `Core.Compliance` (Lean core only) | laws, regulations and standards: exact references, scope, requirements | compliance from checks **plus explicit evidence**; stricter rules |
| `Core.Constants` | the seven defining constants of the SI, Faraday and molar gas constants, standard gravity, all exact fractions; the Stefan–Boltzmann constant with exact bounds | agreement with Physlib's constants |
| `Core.Country` (Lean core only) | ISO 3166-1 country codes, jurisdictions | reading a code gives its country |
| `Core.Credibility` | PCMM scores, requirements and colours (SAND2007-5948, Sections 4–5); NASA-STD-7009B factor levels and thresholds; FDA 2023 risk-informed credibility | **green exactly when every assessment meets its requirement; the aggregation triple is ordered; no NASA gap exactly when the level reaches its threshold** |
| `Core.Dimensional` | dimensional analysis: dimensionless groups, Buckingham's Π theorem, unit independence, normalized equations | **a checked set of groups is complete and independent; any unit-free relation is a relation between the groups (Π theorem); group values do not depend on units; an equation holds exactly when its normalized form does** |
| `Core.Dynamics.CentralDifference` | stability of explicit time steps (central differences, lumped masses): conserved discrete energy, a bound on the highest frequency from the rows of the stiffness | **if `Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ` for every row `i`, the central difference scheme is stable** |
| `Core.Dynamics.Controllability` | controllability and observability (rank tests), checked modulo a prime | **the inputs reach any state in `n` steps**, **the first `n` readings give the starting state**; otherwise **a combination the inputs never change**, **a change the sensors never see** |
| `Core.Dynamics.Lyapunov.Continuous` | exact Lyapunov certificates for `ẋ = A x` (`P`, `ε`, `α`, two `LDLᵀ` factorisations) | **exponential decay** `V(x(t)) ≤ e^{−2αt} V(x(0))` for every real solution, transient bound per state, **tighter bound for each state** (`(P⁻¹)ᵢᵢ`), **convergence to 0** |
| `Core.Dynamics.Lyapunov.Discrete` | exact Lyapunov certificates (`P`, `ε`, `ρ`, two `LDLᵀ` factorisations) | **exponential decay** `V(x_k) ≤ ρᵏ V(x₀)`, transient bound per state, **tighter bound for each state** `(Aᵏx)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x)`, **convergence to 0** |
| `Core.Dynamics.Lyapunov.Disturbance` | `x[k+1] = A x[k] + w[k]` with bounded `w` (rounding, quantisation) | **input-to-state stability with an explicit ultimate bound**, and a tighter one for each state |
| `Core.Dynamics.Lyapunov.DwellTime` | switching slowly enough: one Lyapunov matrix per mode, a cost per switch, a dwell time `τ` | switches `τ` apart give at most `1 + k/τ` switches; **`V(x[k]) ≤ jump θ^{⌊k/τ⌋} V(x[0])`** with dwell time, and with average dwell time |
| `Core.Dynamics.Lyapunov.Polytopic` | bounded uncertain parameters: every matrix in the convex hull of the corner models, possibly changing at every step | a certificate common to the corners gives **decay and per-state bounds for every matrix in their hull** |
| `Core.Dynamics.Lyapunov.SOS` | polynomial Lyapunov functions for `ẋ = f(x)` with `f` polynomial, by sums of squares (`V`, `ε`, `α`, two Gram forms) | `V(x(t)) ≤ e^{−2αt} V(x(0))` along every motion, **a bound on every state** `x(t)ᵢ² ≤ e^{−2αt} V(x(0))/ε`, **convergence to 0** when `α > 0`; with a level `c` and a multiplier (`SOSRegionCert`), the same for **every motion that starts in the region** `V < c` (a region of attraction; comparison lemma) |
| `Core.Dynamics.Lyapunov.SOSDiscrete` | polynomial Lyapunov functions for `x[k+1] = f(x[k])` with `f` polynomial (`V`, `ε`, `ρ`, a level and a multiplier, three Gram forms; `V∘f` computed exactly by substitution) | `V(f(x)) ≤ ρ V(x)` in the region, **every motion that starts in it stays there**, `x[k]ᵢ² ≤ ρᵏ V(x[0])/ε`, **convergence to 0** when `ρ < 1`; global without multiplier |
| `Core.Dynamics.Lyapunov.Switched` | switched systems `x[k+1] = A_{s(k)} x[k]`: one Lyapunov certificate common to every mode | **exponential decay for every switching sequence**, per-state bounds, **convergence to 0** |
| `Core.Dynamics.MatrixExp` | the motion `x(t) = exp(t A) x₀` of `ẋ = A x` (matrix exponential) | **it solves the equation**, and **no other motion does**: one per starting state; with a Lyapunov certificate, **it returns to rest from every starting state** |
| `Core.Dynamics.Potential` | potential, ranking and Lyapunov functions on any step map | **amortised cost bound**, **ranking (iteration) bound**, geometric contraction |
| `Core.Dynamics.Stability` | invariant sets, Lyapunov functions | sublevel invariance, ranking-function reachability, quadratic test `AᵀPA ≼ P` |
| `Core.Dynamics.StateSpace` | `StateSpace R σ ι ο`, `DLTI R n m p`, `ContLTI` | superposition, free/forced split, `x_k = Aᵏ x₀`, CT equilibria |
| `Core.Elementary.CosPi` | exact bounds for `cos (π c)` at a fraction `c` | **`cos (π c)` within about `10⁻¹⁹ (1 + |c|)`** |
| `Core.Elementary.Exp` | exact bounds for `exp` and `log` | **`expLo q ≤ eᑫ ≤ expHi q`, within about 10⁻¹⁵** |
| `Core.Elementary.Log` | exact bounds of logarithms | **`lo ≤ log q ≤ hi`** for any positive rational |
| `Core.Elementary.Sqrt` | exact bounds of square roots | **`lo ≤ √q ≤ hi`**, checked by squaring |
| `Core.Elementary.Trig` | exact bounds for `sin`, `cos` and `π` | **`sin c` and `cos c` within a proved error, about 10⁻¹⁹; `piLo < π < piHi`** |
| `Core.Equations.Krawczyk` | systems of equations solved by a program (Krawczyk test) | **if the test passes, the equations have exactly one solution in the box, for every value of the parameters** |
| `Core.Equations.Root` | roots of nonlinear equations | **formulas are continuous where their range exists; a sign change means a root** |
| `Core.FiniteElement.Brick` | finite element error on a solid made of bricks | **the energy of the error of every exact solution is at most `η²`**, also when the slope blows up along edges |
| `Core.FiniteElement.DivTri` | the divergence theorem on a triangle | **the flow out through the three sides equals the integral of the divergence**, for any triangle; the derivatives need only be integrable |
| `Core.FiniteElement.ElasBrick` | error bounds for 3D linear elasticity on bricks | **the energy of the error is at most a number the checker computes exactly**, whatever the true displacement; its strains may blow up near edges and corners |
| `Core.FiniteElement.ElasTri` | error bounds for plane elasticity on triangle meshes | **the energy of the error is at most a number the checker computes exactly**, whatever the true displacement; its strains may blow up near corners |
| `Core.FiniteElement.ElasTriLower` | a lower bound on the error of plane elasticity, and the effectivity of a recovered stress estimate | **the energy of the error of a finite element displacement is at least `r² / N`**, so a Zienkiewicz–Zhu stress estimate gets a proved effectivity range |
| `Core.FiniteElement.PlateGoal` | one number from a plate solution, such as an average over a region | **the number lies within `η η*` of a value computed exactly** (a second, dual problem) |
| `Core.FiniteElement.Quality` | mesh quality: positive Jacobians of triangles, bilinear quadrilaterals and tetrahedra, bounds on angles (dihedral angles in space) and edge lengths | **a bilinear quadrilateral whose Jacobian is positive at its corners has a positive Jacobian everywhere**; exact cosine tests without square roots |
| `Core.FiniteElement.Tri` | error bounds for finite elements on triangle meshes | **the error in energy is at most a number the checker computes exactly**, whatever the true solution; its slope may blow up near corners |
| `Core.FiniteElement.TriCover` | triangles that do not overlap | **if a line separates each pair of triangles, the integral over the region is the sum over the triangles** |
| `Core.FiniteElement.TriGoal` | a range for one number on triangle meshes | **a quantity such as a torsion constant or an average stress lies in a range computed exactly**, whatever the true solution |
| `Core.FiniteElement.TriLower` | a lower bound on the energy of the error of finite elements on triangles; the effectivity of an error estimate such as Zienkiewicz–Zhu | **the energy of the error is at least `r² / N`** for any test function; with the upper bound, **a proved range for the effectivity index of any estimate** |
| `Core.FixedPoint` | intervals with ends on the grid `2^-p`, rounded outward | **sums, products and quotients by whole numbers keep the true value inside** |
| `Core.Float` | binary floating-point formats and rounding to nearest, ties to even, on fractions | **the error model `|fl(x) − x| ≤ u|x| + η` proved from the rounding**; no overflow below the largest finite number |
| `Core.Float.Cholesky` | the rounding error of `A x = b` solved by Cholesky's method (`L Lᵀ`, square roots) and substitution, in floating point, against the exact solution | every run in the format, the square roots correctly rounded, is within the checker's bound |
| `Core.Float.Error` | the rounding model of a format, sums in any order, dot products, Horner's rule | **proved error bounds of the computed sums, dot products and polynomial values** |
| `Core.Float.Expr` | the rounding error of a formula (additions, subtractions, products, quotients, fused multiply-adds, square roots) on given inputs, in floating point, exact steps detected | every run in the format is within the checker's bound of the exact result |
| `Core.FlowNetwork` | flows on graphs, continuity (Kirchhoff's current law), directed walks | **global balance**, **Tellegen's theorem** (any commutative ring), walks are unit flows, **weak duality along walks** |
| `Core.FlowNetwork.Balance` | P&ID and HVAC diagrams: balance, relief paths | **balance at every node**, so sources give what sinks take; **every vessel has a relief path** with no isolation valve, and enough relief capacity |
| `Core.Formula` | formulas with uncertain inputs (`+ − × ÷`, powers, `√`, `exp`, `log`) | **every value lies in the interval the checker computes** |
| `Core.Formula.CaseTable` | case tables: conditions are ranges of inputs with open or closed ends | **if the finite check passes, exactly one case applies at every real point of the box** (complete and disjoint) |
| `Core.Formula.Derivative` | derivatives of formulas | **the rules give the true derivative; a slope above 0 means only one root** |
| `Core.Formula.MeanValue` | ranges of formulas from their slopes (mean-value form) | **every value on the box lies in the value at the centre plus slope ranges times distances** |
| `Core.Formula.Pin` | fixing an input at one end of its range | **where a formula only rises in an input, its lowest value is at the low end of that input's range** |
| `Core.Formula.Slope` | slopes of formulas between two points | **the change is the slope range times the change of input; a range above 0 means only one root, also with tables** |
| `Core.Formula.Uncertainty` | measurement uncertainty: combining the uncertainties of inputs through a formula | **the mean square deviation of the result is at most `(Σ Lᵢ uᵢ)²` whatever the correlations**; for a linear model with independent inputs, the GUM formula exactly |
| `Core.Gas` | ideal gases with heat capacities that change with temperature (NASA Glenn polynomials); ideal mixtures | **enthalpy is the antiderivative of the heat capacity, entropy that of `c_p/T`**; exact bounds at any rational temperature |
| `Core.Gas.Mixture` | heat and entropy changes of ideal gas mixtures (air, flue gas, fuel gas) | **exact bounds of the heat and the entropy change** |
| `Core.Gas.Nasa` | NASA Glenn coefficients of N₂, O₂, Ar, CO₂, H₂O, CO, H₂, CH₄, 200 K to 6000 K | data, checked against the report's table at 298.15 K |
| `Core.Grammar` | context-free grammars, leftmost derivations, ambiguity witnesses, LL(1) sets and tables, useful productions | **an LL(1) certificate proves a grammar unambiguous**; two derivations prove it ambiguous; ranks and depths prove every production useful |
| `Core.Graph` (Lean core only) | `Edge n`, `FinGraph n`, reachability | **decidable connectivity**: the checker is sound and complete |
| `Core.HeatCycle` | heat cycle of any power plant | **no cycle beats Carnot**; waste heat and cooling water |
| `Core.IntRange` | integer computations and loops with declared ranges (types); tables of cases over integer variables | **no overflow for every input within its range**, at every pass of a loop, from interval evaluation on pieces of the inputs; **no gap and no overlap** in a table of cases |
| `Core.Interval` | interval arithmetic over any ordered field | **`+ − × ÷` keep every value inside the result** |
| `Core.LR1` | LR(1) items and automata, shift-reduce parsing, conflicts | **an LR(1) (or LALR(1)) automaton without conflicts proves a grammar unambiguous** |
| `Core.Linear.Program` | linear programs and their prices (duality) | **every plan costs at least `b ⬝ y`**; a small gap proves a plan nearly optimal |
| `Core.Linear.SparseCheck`, `Core.Linear.SparseSolve` | error bounds for large sparse symmetric models, from a rounded Cholesky factor | **`K` is at least `μ` stiff; every entry of `u − v` is at most `|r| / μ`**; the solution exists |
| `Core.Linear.VerifiedSolve` | error bounds for approximate solutions of `K u = f` | **every entry of `u − v` is at most `ρ / (1 − q)`**; `K` is invertible |
| `Core.ListChain` | a test that each element of a list is related to the next | **the test is `List.IsChain`** |
| `Core.MatQ` | matrices over `Rat` that the checker runs without Mathlib (products, transposes, blocks, `LDLᵀ` certificates), indexed by `Fin n` and sums and products of index types | every operation is Mathlib's on `Matrix` |
| `Core.Mealy` | deterministic Mealy machines, bisimulations and simulations between two of them | **a relation closed under the inputs proves two machines equivalent, or one conforming to the other, for every sequence of inputs** |
| `Core.Modes` | natural frequencies kept out of bands (resonance) | **if `M` and `K Z K − (a + b) K + a b M` are positive definite, no mode has `λ` in `[a, b]`** |
| `Core.Modes.Combination` | combining modal peaks: SRSS, CQC with Der Kiureghian's correlation | `0 ≤ ρ ≤ 1`, `ρ(1) = 1`, symmetric in `β` and `1/β`; **exact bounds of the combined value** from rational bounds of each `ρ` |
| `Core.Modes.Count`, `Core.Modes.Basis`, `Core.Modes.Shape` | counting natural frequencies below a value; a full set of modes exists; how close a computed shape is | **exactly as many frequencies lie below `σ` as `K − σ M = L D Lᵀ` has negative pivots** |
| `Core.Modes.Residual` | natural frequencies enclosed from computed mode shapes and their residuals, for sparse models with lumped masses | **some mode has `(λ − μ)² vᵀ M v ≤ rᵀ M⁻¹ r`** |
| `Core.NeuralNet` | feed-forward ReLU networks, interval bound propagation, input splitting | **every input in a box gives an output within the computed bounds** |
| `Core.NeuralNet.Farkas` | proofs of properties of ReLU networks by case splits on neurons and Farkas multipliers, as complete verifiers search for them | **a passing proof tree shows that every input in the box (cut by linear input constraints, if any) meets every claim** |
| `Core.NeuralNet.FloatGap` | the distance between a ReLU network run in floating point and its exact twin, at the same input | **every input in a box gives, in floating point, outputs within the propagated gaps of the exact outputs** |
| `Core.NeuralNet.Graph` | networks as graphs of sparse affine maps, ReLU, leaky ReLU, sums, max pooling, sigmoid, tanh and softmax | **every input in a box gives an output within the computed bounds** |
| `Core.NeuralNet.GraphFloat` | network graphs (sparse affine maps, ReLU, leaky ReLU, sums, max pooling; sigmoid, tanh, softmax with a declared library accuracy) run in floating point, mixed precision | **every input in a box gives, in floating point, an output within the computed bounds** (for smooth activations, if the library meets its declared accuracy) |
| `Core.NeuralNet.QuantGap` | the distance between a quantised network in integer arithmetic and its reference network, at the same input, with the quantisation of the input | **every input in a box gives, through the quantised network, dequantised outputs within the propagated gaps of the reference outputs** |
| `Core.NeuralNet.Quantized` | quantised networks in integer arithmetic: zero points, fixed-point multipliers, rounding rules, clamps | **every input in a box gives an output within the computed bounds**, and no accumulator overflows |
| `Core.NeuralNet.Rounded` | rounding to nearest in a binary format, sums in any order, ReLU networks run in floating point | **every input in a box gives, in floating point, an output within the computed bounds** |
| `Core.NeuralNet.Slope` | interval bounds on the slopes of network graphs | **monotonicity and Lipschitz bounds of a network over a box of inputs** |
| `Core.ODE`, `Core.ODE.Check`, `Core.ODE.Euclid`, `Core.ODE.Coord`, `Core.ODE.Path`, `Core.ODE.Matrix` | trajectories of differential equations | **every true solution stays within the Grönwall bound of a solver's path; errors shrink when the system damps them, also when it swings (in new coordinates); one path covers a range of parameters** |
| `Core.Parallel` | sums and checks over a list, one task per chunk | **equal to the plain sum and check, by proof** |
| `Core.Poly`, `Core.FiniteElement.Bar` | exact integrals of polynomials; error bounds of finite elements on a bar | **every exact solution is within `tol` of the finite element solution when `L η² / (2a) ≤ tol²`** |
| `Core.Poly.Multi` | polynomials in any number of variables (lists of terms) | sums, products, powers, substitution, partial derivatives, Gram forms `z(x)ᵀQz(x)`; **the chain rule** along a curve; **same coefficients, same values** (exact identity check) |
| `Core.Poly.Three`, `Core.FiniteElement.DivBox` | polynomials in three variables; the divergence theorem on a box | **the flow out of a box equals the integral of the divergence**, also for fields that blow up along the box's edges |
| `Core.Poly.Tri` | polynomials on triangles | values along a side, and **the exact integral over a triangle** |
| `Core.Poly.Two`, `Core.FiniteElement.Plate` | polynomials in two variables; finite element error on a rectangle | **the energy of the error of every exact solution is at most `η²`** (divergence theorem on each cell) |
| `Core.QuadForm`, `Core.QuadForm.Deriv`, `Core.QuadForm.Convex` | quadratic forms, exact positive-semidefiniteness certificates (`LDLᵀ`), derivatives along trajectories, convexity | transfer from `ℚ` to `ℝ`; **bound on one component** `xᵢ² ≤ (P⁻¹)ᵢᵢ xᵀPx`; a bound `xᵀPx ≤ c` at a few points **holds on their convex hull** |
| `Core.Reliability` | systems of parts that fail independently | weakest link; spare parts; **voting helps only if each part works more often than not** |
| `Core.Reliability.FaultTree` | fault trees: AND and OR gates over basic events | **the top event's probability is within the computed range, for every probability model that fits the data** |
| `Core.Reliability.Hierarchy` | capacity design, a hierarchy of strengths: fuses with an overstrength, and the parts they protect | a checked design **keeps every protected part within its strength whatever the fuses carry up to their overstrength**; the fuses can all reach their strength first |
| `Core.Reliability.Redundancy` | redundancy, single failure | `k` out of `n` tolerates `f` failures exactly when `k + f ≤ n` |
| `Core.Reliability.SinglePoint` | single points of failure in a fault tree | **an event listed causes the top event alone; with the claim, none does** |
| `Core.Saturation` | saturation kinetics `a s / (K + s)` | bounds, monotonicity, half-saturation, inverse, double-reciprocal form |
| `Core.SparseModel` | sparse models fitted to data from a library of candidate terms | **no model using only excluded terms fits** (Farkas); **irreducible** and **sparsest** models, checked exactly |
| `Core.StateMachine` | state machines with integer variables, interval guards and affine assignments | **determinism, freedom from deadlock and reachability of every state**, each from a certificate checked in linear time |
| `Core.Statistics.Binomial` | exact binomial tails `P(X ≤ k)`, their recurrence, Mathlib's binomial distribution | **`P(X ≤ k)` decreases as the failure probability grows**, so one exact value bounds every failure probability beyond it |
| `Core.Statistics.Poisson` | Poisson tails `P(N ≤ k)`, exact partial sums and a certified bound on `e^{−m}` | **`P(N ≤ k)` decreases as the mean grows**, so one certified value bounds every rate beyond it |
| `Core.Structure.Energy` | energy of linear structures | **Maxwell–Betti**, **minimum potential energy**, Clapeyron |
| `Core.Structure.Envelope` | load combinations with factor ranges; superposition | **every combination gives at most `worst`**, and one reaches it |
| `Core.Structure.LimitAnalysis` | plastic collapse of structures | **every static load factor is at most every kinematic one** |
| `Core.Structure.PolygonSection` | cross-sections bounded by polygons, with holes: area, centroid, second moments as exact sums over the edges; exact checks that rings are simple, apart and nested | triangle moments add like signed areas; **the moments do not depend on the fan point**; **parallel axis laws**; centroidal moments are those of the centred section |
| `Core.Structure.Stability` | stability under load (energy criterion) | **stable at 0 and at `λ` ⇒ stable between; a trial shape bounds the critical factor from above** |
| `Core.Table` | tables read by linear interpolation | **the value on `[a, b]` lies between the computed ends; the interpolation is continuous** |
| `Core.Table.Curve` | tables read on smooth curves (cubic Hermite) | **on any range, the curve lies between the lowest and highest control value of the part read; its slope between those of its control polygon** |
| `Core.Table.CurveTwoInputs` | tables of two inputs read on smooth curves (pump and heat pump charts) | **on any box, the value and its slopes along both inputs stay within bounds from the rows' curves; the table has no jumps** |
| `Core.Table.TwoInputs` | tables of two inputs (one row per value of the second input) | **the value stays within the ranges of the rows in use; it is continuous in both inputs** |
| `Core.Uncertainty` | tolerances, measurement errors | worst case of sums (**it can happen**) and products |
| `Core.UnitCheck` | units as exact sizes and dimensions, the SI units, prefixes and accepted non-SI units, terms of equations | **dimensional consistency and exact conversion factors** of the equations of a program |
| `Core.Units` | `Dim` (Physlib dimensions over the 7 SI base quantities), `Quantity d α`, `hooke`, units | dimension identities (`stiffness * length = force`, …) |
| `Core.Validation.AreaMetric` | area validation metric, with p-boxes | **the exact sum is the integral of the area between the distributions** |
| `Core.Validation.Comparison` | validation comparison error and validation uncertainty (after ASME V&V 20-2009; root-sum-square and conservative aggregations, cases 1A and 2*) | **exact decision of `U_val ≤ b`; the model error bound `|δ| ≤ U_val + |E|`** |
| `Core.Validation.Paired` | paired comparison of simulated and measured values at the same sites (RMS error, Pearson's correlation, bias), as in Pathmanathan and Gray 2018 | **exact decision of `RMS ≤ b` and `r ≥ r_min`, the square roots squared out** |
| `Core.Validity` | range of validity computed from tests | outside the tests, **no proof** |
| `Core.VarietyReduction` | choosing few part types (bolts, profiles, bar sizes) to serve many uses | **every use is served by a part meeting its rules**; **no choice of at most `K` types is cheaper than a bound from prices** |
| `Core.Verification.Cohort` | mesh studies repeated over a cohort of cases (Galappaththige et al. 2022): the error of each case against its finest mesh, absolute or by the scaled infinity norm, and the coefficient of variation of the errors | **every sample of every case within the bound; the coefficient of variation decided exactly, the square root squared out** |
| `Core.Verification.GridConvergence` | grid convergence index, with a fixed rule for its factor of safety and order | **a claimed numerical uncertainty is at least the GCI, checked exactly** |
| `Core.Verification.Order` | observed order of accuracy from two meshes | **a bound on the observed order is an exact comparison of fractions** |
| `Core.Water` | water and steam (IAPWS-IF97, regions 1, 2, 4) | **values only with a proof that the point is in range**; exact saturation side |
| `Core.Water.Balance` | energy balances of boilers and turbines | **heat matches the steam flow**, with water states proved in range |
| `Core.Water.Entropy` | entropy of water, steam and wet steam; second law for turbines | **a turbine that lowers the entropy is refused** |
| `Core.Water.Wet` | wet steam: boiling water, dry steam and their mix | **exact bounds** although the saturation pressure is irrational |
