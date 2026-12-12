# Core

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Core.Units` | `Dim` (Physlib dimensions over the 7 SI base quantities), `Quantity d α`, `hooke`, units | dimension identities (`stiffness * length = force`, …) |
| `Core.Bounds` | `Pos`, `NonNeg`, `InRange`, `PosUnit` | closure of positivity, unit conversion round trip |
| `Core.SinglePoint` | single points of failure in a fault tree | **an event listed causes the top event alone; with the claim, none does** |
| `Mechanical.Machine.Fasteners` | metric threads M1–M64 and bolt classes 4.6–12.9 (catalogs) | **the stress area used is at most the true one** |
| `Mechanical.Machine.Fits` | hole and shaft fits (H7/g6, …), 0 to 120 mm (catalog) | **any pair made within limits has a gap in the computed range** |
| `Mechanical.Machine.Tools` | spanner and hex key sizes for M1–M64 (catalog); toolkits | **every fastener can be turned with a tool from the kit** |
| `Civil.Steel.Profiles` | steel beams: IPE 80–600, HEA and HEB 100–1000 (catalogs) | catalog data; secondary source, to be checked |
| `Core.Catalog` | catalogs of standard parts (named items, version, source) | **a part found by name is in the catalog** |
| `Core.Compliance` (Lean core only) | laws, regulations and standards: exact references, scope, requirements | compliance from checks **plus explicit evidence**; stricter rules |
| `Core.Country` (Lean core only) | ISO 3166-1 country codes, jurisdictions | reading a code gives its country |
| `Core.Validity` | range of validity computed from tests | outside the tests, **no proof** |
| `Core.Redundancy` | redundancy, single failure | `k` out of `n` tolerates `f` failures exactly when `k + f ≤ n` |
| `Core.Graph` (Lean core only) | `Edge n`, `FinGraph n`, reachability | **decidable connectivity**: the checker is sound and complete |
| `Core.FlowNetwork` | flows on graphs, continuity (Kirchhoff's current law), directed walks | **global balance**, **Tellegen's theorem** (any commutative ring), walks are unit flows, **weak duality along walks** |
| `Core.FlowBalance` | P&ID and HVAC diagrams: balance, relief paths | **balance at every node**, so sources give what sinks take; **every vessel has a relief path** with no isolation valve, and enough relief capacity |
| `Core.Reliability` | systems of parts that fail independently | weakest link; spare parts; **voting helps only if each part works more often than not** |
| `Core.Uncertainty` | tolerances, measurement errors | worst case of sums (**it can happen**) and products |
| `Core.Calculus` | functions with the same derivative | same derivative and start, so equal |
| `Core.HeatCycle` | heat cycle of any power plant | **no cycle beats Carnot**; waste heat and cooling water |
| `Core.Water` | water and steam (IAPWS-IF97, regions 1, 2, 4) | **values only with a proof that the point is in range**; exact saturation side |
| `Core.SteamBalance` | energy balances of boilers and turbines | **heat matches the steam flow**, with water states proved in range |
| `Core.WetSteam` | wet steam: boiling water, dry steam and their mix | **exact bounds** although the saturation pressure is irrational |
| `Core.LogBounds` | exact bounds of logarithms | **`lo ≤ log q ≤ hi`** for any positive rational |
| `Core.VerifiedSolve` | error bounds for approximate solutions of `K u = f` | **every entry of `u − v` is at most `ρ / (1 − q)`**; `K` is invertible |
| `Core.SparseCheck`, `Core.SparseSolve` | error bounds for large sparse symmetric models, from a rounded Cholesky factor | **`K` is at least `μ` stiff; every entry of `u − v` is at most `|r| / μ`**; the solution exists |
| `Core.LinearProgram` | linear programs and their prices (duality) | **every plan costs at least `b ⬝ y`**; a small gap proves a plan nearly optimal |
| `Core.Energy` | energy of linear structures | **Maxwell–Betti**, **minimum potential energy**, Clapeyron |
| `Core.LimitAnalysis` | plastic collapse of structures | **every static load factor is at most every kinematic one** |
| `Core.Envelope` | load combinations with factor ranges; superposition | **every combination gives at most `worst`**, and one reaches it |
| `Core.Interval` | interval arithmetic over any ordered field | **`+ − × ÷` keep every value inside the result** |
| `Core.Formula` | formulas with uncertain inputs (`+ − × ÷`, powers, `√`, `exp`, `log`) | **every value lies in the interval the checker computes** |
| `Core.ExpBounds` | exact bounds for `exp` and `log` | **`expLo q ≤ eᑫ ≤ expHi q`, within about 10⁻¹⁵** |
| `Core.Stability` | stability under load (energy criterion) | **stable at 0 and at `λ` ⇒ stable between; a trial shape bounds the critical factor from above** |
| `Core.Root` | roots of nonlinear equations | **formulas are continuous where their range exists; a sign change means a root** |
| `Core.TrigBounds` | exact bounds for `sin`, `cos` and `π` | **`sin c` and `cos c` within a proved error, about 10⁻¹⁹; `piLo < π < piHi`** |
| `Core.Table` | tables read by linear interpolation | **the value on `[a, b]` lies between the computed ends; the interpolation is continuous** |
| `Core.MeanValue` | ranges of formulas from their slopes (mean-value form) | **every value on the box lies in the value at the centre plus slope ranges times distances** |
| `Core.Curve` | tables read on smooth curves (cubic Hermite) | **on any range, the curve lies between the lowest and highest control value of the part read; its slope between those of its control polygon** |
| `Core.Krawczyk` | systems of equations solved by a program (Krawczyk test) | **if the test passes, the equations have exactly one solution in the box, for every value of the parameters** |
| `Core.FaultTree` | fault trees: AND and OR gates over basic events | **the top event's probability is within the computed range, for every probability model that fits the data** |
| `Core.Poly`, `Core.Hypercircle` | exact integrals of polynomials; error bounds of finite elements on a bar | **every exact solution is within `tol` of the finite element solution when `L η² / (2a) ≤ tol²`** |
| `Core.Poly2`, `Core.Hypercircle2` | polynomials in two variables; finite element error on a rectangle | **the energy of the error of every exact solution is at most `η²`** (divergence theorem on each cell) |
| `Core.Poly3`, `Core.Div3` | polynomials in three variables; the divergence theorem on a box | **the flow out of a box equals the integral of the divergence**, also for fields that blow up along the box's edges |
| `Core.Hypercircle3` | finite element error on a solid made of bricks | **the energy of the error of every exact solution is at most `η²`**, also when the slope blows up along edges |
| `Core.DivTri` | the divergence theorem on a triangle | **the flow out through the three sides equals the integral of the divergence**, for any triangle; the derivatives need only be integrable |
| `Core.CaseTable` | case tables: conditions are ranges of inputs with open or closed ends | **if the finite check passes, exactly one case applies at every real point of the box** (complete and disjoint) |
| `Core.ModalCombination` | combining modal peaks: SRSS, CQC with Der Kiureghian's correlation | `0 ≤ ρ ≤ 1`, `ρ(1) = 1`, symmetric in `β` and `1/β`; **exact bounds of the combined value** from rational bounds of each `ρ` |
| `Core.PolygonSection` | cross-sections bounded by polygons, with holes: area, centroid, second moments as exact sums over the edges; exact checks that rings are simple, apart and nested | triangle moments add like signed areas; **the moments do not depend on the fan point**; **parallel axis laws**; centroidal moments are those of the centred section |
| `Core.MvPoly` | polynomials in any number of variables (lists of terms) | sums, products, powers, substitution, partial derivatives, Gram forms `z(x)ᵀQz(x)`; **the chain rule** along a curve; **same coefficients, same values** (exact identity check) |
| `Core.PolyTri` | polynomials on triangles | values along a side, and **the exact integral over a triangle** |
| `Core.HypercircleTri` | error bounds for finite elements on triangle meshes | **the error in energy is at most a number the checker computes exactly**, whatever the true solution; its slope may blow up near corners |
| `Core.TriCover` | triangles that do not overlap | **if a line separates each pair of triangles, the integral over the region is the sum over the triangles** |
| `Core.TriGoal` | a range for one number on triangle meshes | **a quantity such as a torsion constant or an average stress lies in a range computed exactly**, whatever the true solution |
| `Core.PlateGoal` | one number from a plate solution, such as an average over a region | **the number lies within `η η*` of a value computed exactly** (a second, dual problem) |
| `Core.ModeCount`, `Core.ModeBasis`, `Core.ModeShape` | counting natural frequencies below a value; a full set of modes exists; how close a computed shape is | **exactly as many frequencies lie below `σ` as `K − σ M = L D Lᵀ` has negative pivots** |
| `Core.Modes` | natural frequencies kept out of bands (resonance) | **if `M` and `K Z K − (a + b) K + a b M` are positive definite, no mode has `λ` in `[a, b]`** |
| `Core.Curve2` | tables of two inputs read on smooth curves (pump and heat pump charts) | **on any box, the value and its slopes along both inputs stay within bounds from the rows' curves; the table has no jumps** |
| `Core.Pin` | fixing an input at one end of its range | **where a formula only rises in an input, its lowest value is at the low end of that input's range** |
| `Core.Table2` | tables of two inputs (one row per value of the second input) | **the value stays within the ranges of the rows in use; it is continuous in both inputs** |
| `Core.ODE`, `Core.ODECheck`, `Core.ODEEuclid`, `Core.ODECoord`, `Core.ODEPath`, `Core.ODEMatrix` | trajectories of differential equations | **every true solution stays within the Grönwall bound of a solver's path; errors shrink when the system damps them, also when it swings (in new coordinates); one path covers a range of parameters** |
| `Core.Slope` | slopes of formulas between two points | **the change is the slope range times the change of input; a range above 0 means only one root, also with tables** |
| `Core.Derivative` | derivatives of formulas | **the rules give the true derivative; a slope above 0 means only one root** |
| `Core.SteamEntropy` | entropy of water, steam and wet steam; second law for turbines | **a turbine that lowers the entropy is refused** |
| `Core.Potential` | potential, ranking and Lyapunov functions on any step map | **amortised cost bound**, **ranking (iteration) bound**, geometric contraction |
| `Core.Saturation` | saturation kinetics `a s / (K + s)` | bounds, monotonicity, half-saturation, inverse, double-reciprocal form |
| `Core.QuadForm`, `Core.QuadForm.Deriv`, `Core.QuadForm.Convex` | quadratic forms, exact positive-semidefiniteness certificates (`LDLᵀ`), derivatives along trajectories, convexity | transfer from `ℚ` to `ℝ`; **bound on one component** `xᵢ² ≤ (P⁻¹)ᵢᵢ xᵀPx`; a bound `xᵀPx ≤ c` at a few points **holds on their convex hull** |
| `Core.Dynamics.StateSpace` | `StateSpace R σ ι ο`, `DLTI R n m p`, `ContLTI` | superposition, free/forced split, `x_k = Aᵏ x₀`, CT equilibria |
| `Core.Dynamics.Stability` | invariant sets, Lyapunov functions | sublevel invariance, ranking-function reachability, quadratic test `AᵀPA ≼ P` |
| `Core.Dynamics.Lyapunov.Discrete` | exact Lyapunov certificates (`P`, `ε`, `ρ`, two `LDLᵀ` factorisations) | **exponential decay** `V(x_k) ≤ ρᵏ V(x₀)`, transient bound per state, **tighter bound for each state** `(Aᵏx)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x)`, **convergence to 0** |
| `Core.Dynamics.Lyapunov.Continuous` | exact Lyapunov certificates for `ẋ = A x` (`P`, `ε`, `α`, two `LDLᵀ` factorisations) | **exponential decay** `V(x(t)) ≤ e^{−2αt} V(x(0))` for every real solution, transient bound per state, **tighter bound for each state** (`(P⁻¹)ᵢᵢ`), **convergence to 0** |
| `Core.Dynamics.Lyapunov.SOS` | polynomial Lyapunov functions for `ẋ = f(x)` with `f` polynomial, by sums of squares (`V`, `ε`, `α`, two Gram forms) | `V(x(t)) ≤ e^{−2αt} V(x(0))` along every motion, **a bound on every state** `x(t)ᵢ² ≤ e^{−2αt} V(x(0))/ε`, **convergence to 0** when `α > 0`; with a level `c` and a multiplier (`SOSRegionCert`), the same for **every motion that starts in the region** `V < c` (a region of attraction; comparison lemma) |
| `Core.Dynamics.Lyapunov.SOSDiscrete` | polynomial Lyapunov functions for `x[k+1] = f(x[k])` with `f` polynomial (`V`, `ε`, `ρ`, a level and a multiplier, three Gram forms; `V∘f` computed exactly by substitution) | `V(f(x)) ≤ ρ V(x)` in the region, **every motion that starts in it stays there**, `x[k]ᵢ² ≤ ρᵏ V(x[0])/ε`, **convergence to 0** when `ρ < 1`; global without multiplier |
| `Core.Dynamics.MatrixExp` | the motion `x(t) = exp(t A) x₀` of `ẋ = A x` (matrix exponential) | **it solves the equation**, and **no other motion does**: one per starting state; with a Lyapunov certificate, **it returns to rest from every starting state** |
| `Core.Dynamics.Lyapunov.Disturbance` | `x[k+1] = A x[k] + w[k]` with bounded `w` (rounding, quantisation) | **input-to-state stability with an explicit ultimate bound**, and a tighter one for each state |
| `Core.Dynamics.Lyapunov.Switched` | switched systems `x[k+1] = A_{s(k)} x[k]`: one Lyapunov certificate common to every mode | **exponential decay for every switching sequence**, per-state bounds, **convergence to 0** |
| `Core.Dynamics.Lyapunov.Polytopic` | bounded uncertain parameters: every matrix in the convex hull of the corner models, possibly changing at every step | a certificate common to the corners gives **decay and per-state bounds for every matrix in their hull** |
| `Core.Dynamics.Lyapunov.DwellTime` | switching slowly enough: one Lyapunov matrix per mode, a cost per switch, a dwell time `τ` | switches `τ` apart give at most `1 + k/τ` switches; **`V(x[k]) ≤ jump θ^{⌊k/τ⌋} V(x[0])`** with dwell time, and with average dwell time |
| `Core.Dynamics.Controllability` | controllability and observability (rank tests), checked modulo a prime | **the inputs reach any state in `n` steps**, **the first `n` readings give the starting state**; otherwise **a combination the inputs never change**, **a change the sensors never see** |
