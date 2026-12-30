# Changelog

All notable changes to Englib are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions follow
[Semantic Versioning](https://semver.org/) (pre-1.0: minor versions may break).

## [Unreleased]

## [0.9.9] - 2026-12-30

- MATLAB: if the checker is killed when started directly (MATLAB Online, status 137), the toolbox starts it through the loader of the system (`ld-linux`), with which it runs.

## [0.9.8] - 2026-12-30

- MATLAB: `englib.setup` gives the checker its permission to run again after moving it (`movefile` drops it in MATLAB Online, where the checker was then refused with status 126); the error of a checker that gives no answer names the exit status.

## [0.9.7] - 2026-12-30

- CNC: `G10 L2` (set a work offset), `G90.1` and `G91.1` (centre of an arc by coordinates or from the start), `G64 P Q`;
  the arcs of `G18` and `G19` are held by boxes round each piece of the arc (cut at the extreme points of the circle),
  not by one box.
- CNC: parameters and expressions (`#1 = 10`, `X[#1 * 2 + 5]`, exact fractions, set by a line of their own).
- CNC: `G20` (inches, rounded to a micrometre, the tool wider by 3 µm), `GOTO`, `IF`, `WHILE`, functions and `MOD`, the parameters `#5001` ... of the controller, `G76` and `G87` (the tool anywhere in the square of the shift).
- CNC: `AND`, `OR`, `XOR` (values and conditions) and `G65` (a macro call: the arguments are the local variables `#1` to `#33`).
- MATLAB: `matlab.yml` can attach the toolbox and the Octave package to the draft release (`attach`),
so that File Exchange finds the `.mltbx` when the release is published; `release_archives.sh` reads
the archives of a draft release. The order of a release is written in `packages/README.md`.
- `mold-part`: Python `read_stl` reads a binary or text STL file (welded, rounded to a micrometre); the answer for a part with several faces out of order says how many more there are.
- `mold-part`: Python `suggest_pull` looks for a pull direction and a plane of parting that the checker accepts (the axes, and the normals of the largest faces).
- `mold-part`: three checks that a certificate may ask for, each with its theorem: `noPinch` (the
triangles round each vertex form one ring), `noCrossing` (two triangles without a corner in common
do not meet; a grid of cubes keeps it near-linear) and `minWall` (from the centre of each
triangle, a segment into the part of that length meets no other triangle). The Python producer
has `no_pinch`, `no_crossing` and `min_wall`. Four examples.

## [0.9.6] - 2026-12-29

- `cnc-program` reads more G-code: arcs by their radius (`G2 G3` with `R`, the shorter arc for a positive
  radius and the longer for a negative one; the centre is computed with whole numbers and the arc is widened
  by 2 µm on each side for the rounding; no radius tolerance needed), cutter compensation `G41 G42` (the
  certificate gives the largest distance between the tool axis and the programmed point,
  `machine.cutterCompensationReach`; the tool is then checked wider by it, in a travel smaller by it) and the
  cycles `G73 G84 G85 G86 G89`. The theorem `safe` now says `(c.grown m.grow).Clear` and `Allowed (M.shrink
  m.grow)` for each move. Python: `cutter_compensation_reach`.
- CNC: `G92`, subprograms (`M98 P L`, `O .. M99` after the end of the program), `G74`, and arcs in the planes
  `G18` and `G19` (the checker takes the whole box round the arc: its ends and the extreme points of the circle
  that it passes). `G76` and `G87` stay refused: the controller chooses the direction of the shift.
- New kind `cnc-program`: a milling program (G-code) stays inside the travel of a machine, within its feed and
  spindle limits, and clear of every obstacle (clamps, vise, stock), **at every point of every move** and not at
  sampled steps. Englib reads the G-code itself and refuses any line outside the part that it reads: `G0 G1`,
  offsets `G54`-`G59` and `G53`, spindle and tools, drilling cycles `G81 G82 G83` (`G98 G99`, `R`, `Q`), `G28`
  and `G30`, `G4`, and arcs `G2` and `G3` in the plane of `X` and `Y` (helices too; the controller's radius
  tolerance is given in the certificate; other cycles and cutter compensation come later). The machine states how it makes rapid
  moves (`"straight"`, one axis after the other, or not known: the whole box of the two ends, the strictest).
  The obstacles are prisms of triangles in one tree of boxes, so a program of a million moves takes seconds.
  New `Englib.Core.Clearance` (a segment, a box or an arc against prisms, proved without angles or square roots) and `Englib.Manufacturing.Cnc`.
  Python: `cnc_program_certificate`, `end_mill`, `box_obstacle`, `polygon_obstacle`.
- **MATLAB Online and computers without `xz`**: the release holds the checker also as a `.zip` archive for each system, and `englib.setup` takes it in MATLAB (MATLAB opens it by itself); Octave keeps the `.tar.xz`. `englib.setup` made the program executable after unpacking. The first page of the toolbox and the new page [Englib in MATLAB and Octave](docs/matlab.md) start with a beam checked with no Python, and say first that the toolbox has to be installed.
- New kind `mold-part`: the surface of a part as a triangle mesh is a closed oriented surface (every directed
  edge once, with its reverse once; the edges are sorted, never compared two by two), and every face is on the
  right side of the plane of parting of a two-part mould, faces the way its half of the mould opens (no
  undercut) and is drafted by at least a stated angle (a sine, rounded up by `draft_sine`), with whole numbers
  only. Not checked: self-intersection, wall thickness, the form of the parting, shrinkage. New
  `Englib.Manufacturing.Mold`. Python: `mold_part_certificate`, `draft_sine`. 1 million triangles take
  4.4 s and 460 MB.
- New kind `print-program`: a program (G-code) for a filament printer stays in the build volume and within
  the limits of feed, flow of plastic (whole numbers and squares only) and temperature, with the filament
  moving only after the wait for a temperature at which the firmware lets it, and the retraction within its
  limit, **at every point of every move**. Englib reads the G-code itself (`G0 G1` with `X Y Z E F`,
  `G28`, `G90 G91 M82 M83 G92 E`, `M104 M109 M140 M190`) and refuses any other line; arcs, levelling and
  speed or flow changes come later. New `Englib.Manufacturing.Print`. Python: `print_program_certificate`.
  With `part` (the bead of plastic and the cylinders of the head), the checker draws the beads that the
  extruding moves leave, in the order of the moves, and proves that each fits in the stated width and height
  and that the head never touches the material printed before it (a lift for moves that go sideways without
  extruding): the heater block hitting a first tower while a second is printed, a travel through the last layer.
  `Englib.Core.Clearance` gives each prism a moment of birth (`born`); and the heights are now open (touching a
  clamp from above is allowed, as the page says).
  With `part.rest`, the checker also proves that every line rests on the bed or on the lines below it
  (within a stated overhang across and a stated gap): a leaning tower passes, a staircase of layers that
  hang in the air, or a first layer above the bed, is refused with its line. Python: `rest=(bed, tolerance,
  overhang)`.

## [0.9.5] - 2026-12-28

**Check again the certificates that you made with 0.9.4 or before.** The first entries say where an older
release could give a wrong "proved".

- **Fixed: a proof about the wrong formula** (`englib.robust`, `englib.within` and `englib.root`, also in 0.9.4). A
  comparison with `==` or `!=` on an input, such as `if x == 3:`, was read as if the inputs were never equal, without
  a word: the certificate was right, but about a formula without that branch. **If your formulas have such a
  comparison, check them again.** Other comparisons (`<`, `min`, `max`) were refused, and are not concerned. A
  comparison now needs one answer on the whole ranges, or raises an error that names the line.
- Constants of the type `np.float64` work again with numpy 2 in formulas. `x ** 0.25`, `abs`, `np.minimum`, `np.maximum`
  and `np.hypot` work.
- **The checker refuses inputs that no real thing can have, and claims about nothing.** It accepted some
  certificates whose theorem was true of the formula and useless to an engineer: an efficiency of 90 (meant as 90%),
  a depth below 0, a report with no item. **Version 0.9.4 accepts all of these, except where noted.** Look first at these, where a normal mistake can give a
  wrong "proved": a percentage written as 90 in place of 0.9; the natural frequencies of a structure that is not stable
  (`mode-frequencies`, `frequency-bands`); the area of a parcel whose corners are in a wrong order (`parcel-area`); a
  formula that has no value somewhere (`measurement-uncertainty`); a part or a rating given twice (`operating-range`,
  `machines`, `tool-room`). To be sure, check your certificates again with this version. A certificate with possible
  values keeps its answer. The verified
  certificates keep the proof (`Possible`), and each page says what is refused.
  - **A share outside 0 to 1**, often a percentage, made the claim false in `charge-time`, `chute-slide`,
    `column-capacity`, `crystal-size`, `cutoff-grade`, `diafiltration`, `eclipse-battery`, `electrowinning-mass`,
    `endowment-spending`, `expected-loss`, `field-capacity`, `hydro-power`, `lighting-count`, `pcr`,
    `planet-temperature`, `rain-harvest`, `reactor-temperature` and `regen-energy`; `engine-efficiency`,
    `solar-efficiency` and `recycling` refuse data that give a share above 1, and `compound-return` a loss of more
    than everything.
  - **A negative amount** passed a limit in `aeration`, `biofilter-load`, `bolts`, `box-model`, `box-stack`,
    `build-time`, `cables`, `cancer-risk`, `capital-ratio`, `combustion-air`, `compost`, `concrete-section`,
    `cost-index`, `coulomb-blockade`, `deadweight`, `detection-limit`, `dive-depth`, `drying-water`, `earned-value`,
    `egress-width`, `enzyme-activity`, `fermenter-productivity`, `fibre`, `following`, `fuel-co2`, `grade`,
    `ground-sample`, `hazard`, `irrigation`, `lifts`, `light-depth`, `logic-levels` (the margin), `logic-schematic`
    (times), `loop-load`, `machining-cost`, `muscle-force`, `order-cost`, `oxide-reduction`, `radiation-loss` (a
    temperature in °C), `radio-link` (a sensitivity in dBm), `retaining-wall`, `reverse-osmosis`, `rocket-thrust`,
    `runoff`, `settling-capture`, `sludge-age`, `solar-gain`, `sprayer`, `stall`, `stiff-tie-mass`, `stream-mix`,
    `switching-power`, `tool-room`, `ventilation-flow` and `vortex-shedding`; and a disturbance of negative size in
    `dlti-invariant-ellipsoid`, `ctlti-invariant-ellipsoid`, `dlti-switched-invariant-ellipsoid` and
    `servo-tracking`. `ramp`, `torsion-box` and `thermal-shock` now hold a negative slope, torque or temperature
    jump to the same limit as a positive one.
  - **Made-up values**: `measurement-uncertainty` accepted a formula with the logarithm of a negative number, or
    with an input that the certificate does not list (`VerifiedUncertainty.defined`); `mode-frequencies` and
    `frequency-bands` accepted an unstable structure, whose growing modes were counted as 0 Hz or left out
    (`VerifiedModeFrequencies.steady`, `VerifiedFrequencyBands.steady`); `parcel-area` gave an area for corners out
    of order, where sides cross (`VerifiedParcel.uncrossed`); `guccione-stress` accepted a deformation that turns
    the material inside out.
  - **Empty claims**: a range with its ends the wrong way round in `divider`, and in the constraints of
    `capacity-design` (not in 0.9.4); a factor of 0 or below in the amplified groups of `capacity-design` (not in
    0.9.4); a coverage factor of 0 in `calibration-chain` and `uncertainty-budget`; `modulusBits` 0 in
    `logic-arithmetic`; a ratio of 0 in `vessel`; a steam constant of 0 in `containment`; a limit without a value in
    `machines`; no claim at all in `frequency-bands`, `logic-property` and `net-graph-slopes` (not in 0.9.4); no
    start of a fault or no hazard in `fault-spread`; and nothing to check (no part, item, box, zone, state or
    equation) in `bill`, `box-stack`, `capacity-design`, `clash`, `dc-power-flow` (generators), `feature-control`,
    `float-error-bound`, `fixed-point-controller`, `flow-network-balance`, `forced-vibration`,
    `frame-capacity-design`, `logic-schematic`, `machines`, `mix-ups`, `model-references`, `normalized-equation` and
    `pi-groups` (these two not in 0.9.4), `operating-range`, `static-equilibrium`, `unit-consistency`,
    `vibration-decay`, `dlti-lyapunov`, `ctlti-lyapunov`, `dlti-switched-lyapunov`, `dlti-bounded-real`,
    `ctlti-bounded-real`, `dlti-h2`, `ctlti-h2`, `dlti-lqr`, `dlti-passivity`, `ctlti-passivity`, `dlti-sector`,
    `ctlti-sector`, `ctlti-popov`, `dlti-dwell-time`, `dlti-dwell-time-disturbance` and `response-time-jitter`.
  - **Conflicting data**: something named twice with different values in `logic-schematic` (delays), `machines`,
    `operating-range`, `spanner-swing`, `state-machine` and `tool-room`, where only one of the two was used; and a
    rating in another unit than its place in `operating-range`.
- **Bad news is no longer an `OK`**: a certificate that is right and proves that something is wrong (a
  mechanism, an alarm, a negative net present value, a single point of failure, ...) is reported as
  `WARN` with the reason, and has the field `badNews` in JSON. `englib-check --strict` exits with 1 for it;
  without `--strict` the exit status is still 0, with a last line on standard error.
- **GitHub Action: a certificate that proves bad news now fails the step**, with an annotation that says
  why. Set the new input `fail-on-bad-news` to `false` to allow it.
- **Proofs of other verifiers** (Python `englib_cert.aptp`): `vnnlib_proof_from_aptp` turns the case
  trees that a verifier wrote in the APTP text format into a `vnnlib-proof` certificate. The file only
  suggests the splits; nothing in it is trusted. `relu_proof_certificate` and
  `vnnlib_proof_certificate` take such suggestions as `regions`.
- **Faster search for `relu-proof` and `vnnlib-proof`**: the multipliers of an empty region come from a
  second linear program (the least total violation of its facts) instead of a simplex in pure Python. A
  property of a network with 2 hidden layers of 50 neurons took 124 s and now takes 2.6 s.
- **Arrays in files beside a certificate** (`Englib.Cert.Arrays`): wherever a certificate gives
  an array of numbers, it may give `{"file": "w.npy", "sha256": "..."}` instead. The file is a
  NumPy `.npy` file, or raw little-endian data with `dtype` and `shape`. Element types are
  `float16`, `float32`, `float64` and integers of 8 to 64 bits. Every value is read exactly,
  and nothing is rounded to a decimal.
- The checker refuses a file unless its SHA-256 matches, then checks the certificate as if the
  array were written in its place. A 1000 × 1000 `float32` matrix takes 4 MB instead of 20 MB of
  JSON.
- `Float.Binary.decode` reads the binary interchange encodings of IEEE 754-2019 (clause 3.4).
  `decode_spec` proves that every value it gives is a finite number of the format.
- Python: `array_file` writes `.npy` files without NumPy, `resolve` reads them as the checker
  does, and `check(..., base=folder)` checks certificates that refer to files.
- New example: `relu-float-bounds` with its float32 weights in `.npy` files. A changed file is
  refused.
- **Backward linear bounds in `relu-proof`, `vnnlib-proof` and `relu-deployed`**: two new nodes of the proof
  tree. `{"ranges": true}` narrows the intervals of all the hidden neurons; `{"backward": [...]}` closes a
  leaf from a few slopes, or none. The checker goes back through the layers in exact arithmetic, with any
  slope at each ReLU (`NeuralNet.Farkas.reluConst_le`, `backFrom_le`, `ranges_inv`). Existing certificates
  are read as before.
- **The search for these proofs uses them by default** when numpy is installed (`search="auto"`; the search by
  linear programs is `search="lp"`). On 68 properties of trained networks with up to 200 hidden neurons it
  proves all of them, where the linear programs proved 54 in 900 s each, with proofs about a hundred times
  smaller.
- **Faster checks**: the intervals at the root are computed once per network and box, and shared by the
  disjuncts of a VNN-LIB property.
- **bfloat16, defined by its use** (`Englib.Core.Float`): `Binary.bfloat16_decode` proves that
  the 16 bits of a `bfloat16` encoding decode to the number they give as the upper half of a
  `binary32` encoding. `bfloat16_isFloat_binary32`: every `bfloat16` number is a `binary32`
  number; `bfloat16_mul_isFloat_binary32`: so is the product of two, unless it is not zero and
  below `2^(−134)`, which justifies exact products accumulated in `binary32` (on hardware
  that keeps `binary32` subnormal numbers).
  `bfloat16_roundRaw_err`: rounding to nearest, ties to even, errs by at most
  `2^(−8) |x| + 2^(−134)`. `roundRaw_eq_self`: rounding keeps the numbers of the format.
- **`relu-float-bounds` with subnormal results flushed to zero**: new optional field
  `"subnormals"` (`"keep"`, the default, or `"flush"`, as Cloud TPUs do in `bfloat16`); the
  least positive normal number of each format joins its absolute error.
  `Cert.rounds_fmtOfName_flush` and `Cert.rounds_fmtOfName_e4m3_flush` prove that flushing
  hardware meets this model. Python:
  `relu_float_bounds(..., subnormals="flush")`; new example `examples/python/bfloat16_net.py`
  (`bfloat16` weights, exact products, `binary32` sums, `bfloat16` outputs; refused: the same
  bounds with sums in `bfloat16`).
- The clauses of the OCP 8-bit Floating Point Specification cited for `E5M2` and `E4M3` are now
  5.1 (the formats and Table 1), not 4.2.
- **`capacity-design`: amplified demands and states.**
  - Optional `amplified` groups: demands `D0 + min(k · max(Ω, Ω_min), cap) · D1`, with
    `Ω = min (R − F0) / F` over the group's fuses, the form of the overstrength-amplified
    demands of seismic codes.
  - Optional `states`: the parts are checked at given fuse forces in place of every
    combination.
  - Proved: `Hierarchy.omegaOf_le`, `omegaOf_attained`, `AmpGroup.okB_holds` and
    `Design.states_hold`.
  - `VerifiedCapacityDesign.within_parts` and `fuses_reach` now take the hypothesis that the
    certificate has no `states`.
- `capacity-design`: the columnar form `demandMatrix`, `constraintMatrix` and
  `multiplierMatrix` (one column per fuse or constraint), so that large designs can keep their
  matrices in array files (Python: `capacity_design_certificate(..., columns=True)`, then
  `with_array_files`). The doc page states that a part without multipliers is bounded by the
  fuses' ranges alone.
- `englib-check --json`: a refused certificate has `"outcome"`: `"not-proved"` when its evidence
  (for example the multipliers of `capacity-design`) does not prove its claim but better evidence
  may, `"refused"` otherwise. Python: `CheckResult.outcome`.
- **`capacity-design`: linear constraints on the fuse forces.** A certificate may give
  `constraints` (`lower ≤ Σ factor · force ≤ upper`: an equilibrium, a mechanism, a bound from
  an analysis); the parts are then checked over the fuse forces within the overstrength that
  satisfy them all, each part proving its bound with `multipliers` of the constraints (a dual
  solution of the linear program of its largest and smallest demand), checked exactly
  (`Hierarchy.Design.constrained_parts`). Python: `capacity_design_certificate(...,
  constraints=)`, `constraint_multipliers` (SciPy), `constrained_bounds`.
- The native checker for Linux and Windows no longer holds CaDiCaL, a SAT solver that Lean's runtime starts and Englib never uses: 1.4 MB less on Linux, and no change to the code of the checks.
- **A smaller checker that starts faster**: 23.2 MB for 484 kinds, 14 MB of memory and not 28 for a small
  certificate, 3.3 ms of CPU time per start and not 5.7 (the release archives and wheels for Linux; the
  part of a start that is Lean's own is 1.9 ms). The readers of arrays and fields are compiled once for
  all kinds, catalogs are computed on first use, and the code that runs at start lies side by side
  (`scripts/startup.ld`).
- **Control, `linear-system`, `potential-network` and `frequency-bands` certificates of larger models**:
  the products of matrices that the check stores are now really computed once. A discrete Lyapunov
  certificate with 16 states takes 0.06 s, not 32 s.
- **A guide for civil engineers and researchers** (`docs/civil-engineering.md`, also as a PDF) and a slide deck: a
  small hall part by part (beam, column, truss, frame, concrete, footing, wall), then the results of finite element
  programs, water networks, a model against a few tests, and practice in an office. Every example is run, and its
  output compared, by `scripts/check_ml_guide.py`, which now checks both guides.
- **Claims beside the code** (Python package `englib`): `@englib.proved(flow=(0, 1), ensures=lambda y: …)`
  states a claim about a function on ranges of its inputs. The first call proves it, stores the proof in a
  file, and raises `Disproved` (with a counterexample) or `NotProven`; each later call only checks that its
  inputs are in the proved ranges, and raises `OutsideProof` otherwise. For networks (`englib.network`: layers,
  operations, an ONNX file, a PyTorch `Sequential`), as they run in their number format or in integers, and for
  design formulas. The lightest check that proves the claim is chosen by itself.
- One call for a common question: `englib.same_class`, `close_to`, `trend`, `error_rate`, `few_tests` (its
  exception names the next test), `vnnlib`; `englib.require` checks any certificate and raises;
  `englib.report` lists what was proved, assumed and skipped in the process.
- **Stored proofs**: a file format for all languages (`docs/stored-proofs.md`,
  `schemas/stored-proof.schema.json`), with sample files that a reader must take or refuse
  (`examples/stored-proofs`). Modes `auto`, `stored` and `check` (`ENGLIB_MODE`).
- `englib.solve` and the other checks now raise `englib.CheckerMissing` (still a `RuntimeError`) when the
  checker gives no clear answer, and `Disproved`, `OutsideProof`, `StaleProof` are told apart.
- `englib.prove(function_or_network, claim, **ranges)` proves a claim once, without a decorator. Functions with
  `englib.proved` also take numpy arrays and pandas columns (the exception names the row), dictionaries,
  dataclasses and methods, and ranges in annotations (`englib.Range`).
- The command `englib prove | check | status` for the stored proofs of a project, with exit statuses for continuous
  integration, and a pytest plugin (`pytest --englib`): each claim is a test, with one summary of what is assumed.
- `englib.solve(K, f, x)` no longer accepts a wrong `x` with a large error in its summary: beyond 0.1 % it raises
  (`rel=None` gives the old behaviour). `within` and `robust` raise `Disproved`, with the inputs, for a false limit.
  Searches that find nothing raise `NotProven` (still a `ValueError` where it was one) and respect `strict=False`.
- **`error-rate-bound`**: a new kind for a model judged on a test set: from the outcomes of the
  test items (counted by the checker) or the counts, an upper confidence bound of the error rate
  at level `1 − α` by the exact binomial tail (at least the one-sided Clopper–Pearson bound, at
  every sample size). `Cert.VerifiedErrorRateBound.rejects`, on Mathlib's binomial distribution.
- **`conformal-coverage`**: a new kind for split conformal prediction (arXiv:2107.07511): from
  the calibration scores, the miscoverage `α` and a threshold, the checker computes the rank
  `⌈(n + 1) (1 − α)⌉`, requires that many scores at or below the threshold, recomputes the
  prediction sets of given test items and counts the true labels they hold. Proved: among any
  numbers, tied or not, at least `k` have fewer than `k` strictly below them
  (`Statistics.le_card_rank_lt`), and for exchangeable scores on any probability space the new
  score is at most the threshold with probability at least `1 − α`
  (`Statistics.exchangeable_coverage`, `Cert.VerifiedConformalCoverage.coverage`);
  exchangeability stays evidence. New module `Englib.Core.Statistics.Conformal`. Python:
  `error_rate_bound_certificate`, `conformal_threshold`, `prediction_set`,
  `conformal_coverage_certificate` (`englib_cert.conformal`); example
  `examples/python/conformal_coverage.py`.
- **`conformal-groups`**: a new kind: prediction sets calibrated in each class or operating region,
  with coverage at least `1 − α` proved within each group, for groups of any random size
  (`Cert.CalibratedGroup.coverage`). New module `Core.Statistics.ConformalGroups`.
- **`conformal-alarm`**: a new kind: an alarm for single unusual inputs; an input like the
  calibration ones raises it with probability at most `α`, within each group
  (`Cert.CalibratedGroup.false_alarm`).
- **`conformal-risk-control`**: a new kind (arXiv:2208.02814): the parameter chosen from the losses
  of calibration items keeps the expected loss of a new item at most `α`
  (`Cert.VerifiedRiskControl.risk_control`). New module `Core.Statistics.RiskControl`. The common
  step of these proofs is `Statistics.exchangeable_integral_nonneg` (`Core.Statistics.Exchangeable`).
  Python: `conformal_groups_certificate`, `conformal_alarm_certificate`,
  `conformal_risk_control_certificate`, `group_threshold`; example
  `examples/python/conformal_service.py`.
- **New kind `covering-array`** (`Englib.Core.Experiment.Covering`): a list of tests has every combination of the
  levels of any two (or three, …) factors, with any numbers of levels. Combinations may be forbidden; one that no
  test has must hold a forbidden one, or be proved impossible from them, or be listed as not covered; the missing ones
  are named. Proved: `Cert.VerifiedCovering.covered`, `isComplete`, and a lower bound on the number of tests of any
  such plan (`le_length`).
- Python: `covering_plan`, `covering_certificate`. Example: `examples/python/covering_configurations.py`.
- **New kind `crack-growth`**: a crack that grows by Paris' law does not pass a critical size within a
  number of cycles, **for every value of the stress range, the constants, the first size and the
  geometry in their ranges**, also when they change from cycle to cycle. The geometry factor is a formula or a
  table with its range. Optionally the stress intensity stays within the toughness on the way.
  Python: `crack_growth_certificate`, `crack_growth_cycles`.
- **New certificate kind `critical-speeds`**: a rotor with gyroscopic discs has no critical speed in
  a whole range of speeds, or all its critical speeds are located and none is missed; forward and
  backward whirl apart, for uncertain support stiffness. New in `Core`: `Modes.Pencil`, critical
  values of a pair of matrices for a range of stiffness. Python: `critical_speeds_certificate`,
  `critical_speeds`, `whirl_frequencies`.
- **A checker with only the kinds you need**: `python3 scripts/build_checker.py --kinds ... --field ...`
  builds `englib-check` from the same proved code with a part of the certificate kinds, for devices,
  small containers and web services ([page](docs/custom-checker.md)). A kind it leaves out is
  answered "not checked" (`"outcome": "kind-not-in-build"`), never accepted; `--version` and
  `--report` list its kinds.
- `englib-check --version` prints the version. `--report` now names the function and type behind the
  verdict for `requirements` and `assurance-case` too (they were `null`). `requirements`,
  `assurance-case` and `truss-equilibrium` are listed by their own checker modules, like every other
  kind.
- **New kind `design-of-experiments`** (`Englib.Core.Experiment`): what a plan of tests can estimate for a stated
  linear model (mean, main effects, interactions, powers; any exact levels). For each effect: whether it can be
  estimated, the variance of the estimate as a multiple of that of one test, and the complete list of neglected
  terms that are confused with it. Claims such as "the main effects are clear of the interactions of two factors"
  and the resolution of a plan with two levels are accepted, or refused with the pair that is confused. Proved over
  real random errors: mean and variance of the estimate (`Cert.VerifiedExperiment.integral_estimate`,
  `variance_estimate`), least variance (`Experiment.Problem.variance_le`), and that an effect said not to be
  estimable cannot be found by any method (`not_estimable`).
- Python: `experiment_certificate`, `factorial_plan`, `fractional_plan`, `estimate_effects`. Example:
  `examples/python/screening_plan.py`.
- Dimensional analysis (`Englib.Core.Dimensional`): Buckingham's Π theorem proved for any set
  of groups that a checker has found complete (`PiSet.pi_theorem`, `span`, `independent`,
  `group_invariant`), exact values and ranges of groups, the prediction of a scale model
  (`PiSet.predict`), and normalized equations (`NormEq.normalized_iff`). New kinds
  `pi-groups` (dimensionless, independent and complete groups; ranges of dimensionless numbers),
  `similitude` (scale models: matched groups and the prediction for the prototype) and
  `normalized-equation` (an equation and its dimensionless form). Python: `pi_groups` finds a
  complete set with integer exponents.
- Documents for newcomers: the README shows one example with its real answer, two drawings, and where to start for each
  reader. Daily usage has a table of contents, a drawing for most problems, and real outputs, which CI compares
  (`scripts/check_docs.py --run`). The page on verification and validation follows one study from start to end. The
  certificate format shows a small certificate first. The website groups its pages in menus.
- Fixed: the first example of the npm, crates.io and Maven packages said `complies` for a noise dose of 1.06, which the
  checker refuses.
- **`elastic-tri-error`: lower bounds and the effectivity of stress estimates.** Optional
  `lower` (a test displacement and a proved lower bound on the energy of the error) and
  `recovered` (a recovered stress and a proved range for the effectivity index of its
  Zienkiewicz–Zhu estimate), as `tri-error` has for scalar problems.
  - Proved in `Core.FiniteElement.ElasTriLower`: the principle of virtual work and the
    Cauchy–Schwarz inequality for the material give `r² ≤ E · N`.
  - Python: `elastic_tri_lower` (side and inner bubbles for each part of the displacement),
    `elastic_tri_recovered` (patch recovery or averages); example `elastic_zz_effectivity.py`.
- **`explicit-step`**: a time step is stable for the central difference scheme with lumped
  masses, the scheme of explicit dynamics programs.
  - Proved in `Core.Dynamics.CentralDifference`: the scheme conserves a discrete energy. If
    `xᵀ K x ≤ Λ xᵀ M x` with `Δt² Λ < 4` and `K` is positive semidefinite, the steps of every
    solution stay bounded, and every mode has `Δt² λ < 4`.
  - The checker gets `Λ` from the rows of the stiffness in one pass: `Δt² Σⱼ |Kᵢⱼ| < 4 mᵢ`.
  - The stiffness is given by its upper triangle as three arrays, which can be `.npy` files. For
    plane-stress triangles the row bound proves 83 % of the true limit.
  - A model with 500 000 unknowns and 3.8 million entries checks in about 70 s of CPU time.
  - Python: `explicit_step_certificate`, `upper_triplets`, `row_bound_step`; example
    `explicit_step.py`.
- **New kind `fatigue-history`**: the fatigue damage of an irregular load history. The checker counts the
  cycles by the four-point rainflow method, corrects their mean stress (Goodman) and adds the
  damages by Miner's rule with an S–N curve (power law or points), **for every stress per unit of load in a
  range**. Proved: every turning point is counted exactly once, and the damage grows with the
  load. Python: `fatigue_history_certificate`, `rainflow_cycles`, `fatigue_history_damage`.
- **New kind `few-tests-validation`** (`Englib.Core.Validation.FewTests`): a bound of a quantity, or of the
  error of a model, at every point of a box of inputs, from a few tests and an assumed range of slopes along
  each input (a trend, a greatest slope, or a mixture). The slopes are an assumption about reality, printed
  with every verdict; slopes that two tests contradict are refused. Proved: the bound holds on the whole domain
  (`Cert.VerifiedFewTests.le_high`, `low_le`, `error_le`); bounds on the partial derivatives give the
  assumption (`FewTests.HasSlopes.of_deriv`); a quantity that meets the assumption and all the tests always
  exists (`Cert.VerifiedFewTests.exists_fit`), and the bound is the best possible (`FewTests.exists_through`).
- With `groups`, the slopes are given along dimensionless groups, and the tests and the domain in physical
  quantities, so that a test at another scale counts.
- Python: `few_tests_certificate` writes the certificate or names the most useful next test
  (`FewTestsNotShown`); `few_tests_plan` says before any test how many are needed, and where;
  `few_tests_bounds` and `few_tests_range` give what the tests show. Example: `examples/python/few_tests.py`.
- **`min`, `max` and `abs` in formulas** (`robust`, `formula-cases`, `design-code`, `root`, `equations`, `measurement-uncertainty`,
  trajectories): new operations with exact ranges, and slopes that hold across the corner. From Python, write `min`,
  `max`, `abs`, `np.clip`, `np.minimum` or `np.maximum` as usual, for all ranges. A formula with `abs`, `np.minimum` or
  `np.maximum` is read differently now, so a stored proof about it has to be made again (`englib prove`).
- **`robust` cuts the ranges where a root, a divisor or a logarithm looks undefined**, first the input that causes it. So
  buckling curves with `sqrt(phi**2 - lam**2)` are proved for wide ranges. New theorem `VerifiedRobust.defined`: an
  accepted formula has a value at **every** real point of the ranges.
- Fixed: `robust` could accept a formula that reads a `curve` table outside its points for some inputs, when the result
  only rises or only falls there. The certificate is now refused. In rare cases a correct one is refused too: when the
  argument reaches exactly the end of a `curve` table and its range is not exact. A slightly longer table helps. Also
  refused: an operation with too many arguments,
  such as `add` with three (the third was ignored).
- `formula-cases`: a claim that a formula rises or falls also works with tables, `min`, `max` and `abs`.
- **Four-bar linkages: the classical theorems** (`Mechanical.Linkage.FourBar`): Grashof's theorem for
  any four lengths, with the case of equality; which link turns by the place of the shortest one;
  dead positions; one continuous motion; Freudenstein's equation as an equivalence; the transmission
  angle.
- **`frame-capacity-design`: span loads, pinned members, axial fuses and sections.**
  - `spanLoads`: uniform loads along members, across and along them.
  - Members with `"pinned": true` have no end moments; free bodies may use them (`pins`).
  - A fuse may be a member's axial force (`"end": "axial"`), through a checked upper bound of
    the length (`Frame.axial_scaled`, `VerifiedFrameCD.axial_fuse`).
  - A demand may be taken at a section inside a member (`"at"`, `Frame.atT`).
  - `VerifiedFrameCD.holds` now takes `Frame.SpanEquilibrium`. For frames without span loads
    or pins, use `holds_of_equilibrium`. Fuses are linear forms (`fuseForm`, was `fuseVar`).
- **New certificate kind `frequency-response`**: the vibrations of a machine stay within limits at
  every frequency of a band, for uncertain stiffness, damping and mass, with a proof that the steady
  motion exists and is unique. A narrow peak between two sampled frequencies is found and reported.
  Python: `frequency_response_certificate`, `response_amplitude`.
- **Contact with dry friction** (`friction-contact`, `Mechanical.Contact.Friction`): rigid bodies that
  touch on flat patches, in the plane and in space, with the exact round friction cone. A certificate
  proves that contact forces can balance every load in a polytope, for every friction coefficient at
  least the one given; or, by a virtual motion, that no contact forces can (verdict `cannot-balance`,
  bad news); or force closure of a grasp. The page says what statics of rigid bodies does not decide.
- Python: `friction_contact_certificate`, `force_closure_certificate` and `friction_limits`, which brackets
  the least friction or the largest load. Examples: a ladder, a screw, a block between walls, a milling
  fixture, a robot hand, a stone arch.
- **Products of two variables in network graphs** (`net-graph-proof`, `net-graph-deployed`,
  `net-graph-bounds`, `net-graph-float-bounds`, `net-graph-slopes`, `neural-loop`): new operations `mul`,
  `square`, `exp`, `reciprocal`, `sin`, `cos`, and `softmax` by rows (`row`). A product is bounded by a
  plane with any slopes, its constant computed by the checker at the corners of the box. This opens small
  attention blocks (`matmul_nodes` writes a matrix product of two nodes), polynomial models and
  nonlinear plants. Examples: `attention_proof.py`, `pendulum_sine.py`.
- **A softmax is no longer known by its range only**: `net-graph-proof` and `net-graph-deployed` replace it
  by planes where the proof asks for it. For a network as run, a new theorem bounds how far the computed
  softmax is from the exact one (`SoftmaxError.softF_err`).
- `englib.ivp` proves motions that swing, such as a pendulum: it chooses by itself new coordinates, cubic steps, and
  how many points of the path to use.
- `englib.within` and `englib.proved` find inputs that break a limit at a narrow peak, such as a resonance, and then
  say `Disproved` with these inputs in place of "not proved".
- **New kind `laminate`**: no ply of a composite laminate fails, by classical laminate theory with the
  greatest stress or the Tsai–Wu criterion, at every height of every ply and **for every combination of
  forces and moments in their ranges**. The deformation in balance with the loads is proved to
  exist and to be unique. Python: `laminate_certificate`, `laminate_stiffness`, `laminate_peak`,
  `ply_direction`.
- **Networks ten times larger, or ten to a hundred times faster** (`net-graph-proof`, `net-graph-deployed`,
  `onnx-vnnlib-proof`, `neural-loop`): the checker finds up to 256 backward bounds in one sweep, on packed integers
  (`Englib.Core.Lanes`, `Englib.Core.NeuralNet.Sweep`, `Englib.Core.NeuralNet.GraphFast`). A residual network with
  13,000 neurons and a dense one with 5 million weights take a minute or two of CPU time. Every
  certificate that was accepted still is: what the quick bounds do not prove is checked again as before
  (`GraphFast.check_of_check`, `GraphFast.jobsOk_of_check`).
- **Networks that are nearly the same** (`onnx-vnnlib-proof`, `twins`): the checker bounds the difference of each
  node from its twin in the other network, so that a query on the difference of the outputs of a network and its
  changed copy can be proved.
- **Search**: `onnx_vnnlib_proof_certificate` halves the inputs by trying each of them, and shares the work between
  disjuncts. `net_graph_proof_certificate` and `onnx_vnnlib_proof_certificate` take the splits and slopes of another
  verifier as `hints`.
- **Lean `v4.37.1`, Mathlib and Physlib to match.** Mathlib's new linter asks for the names of projections, which
  `Core.Bounds`, the trusses, the frames and a few others now use.
- The checker refuses JSON nested deeper than 10,000 levels (`Json.Parser.maxDepth`), after Lean's own parser: a
  hostile file could use hundreds of megabytes of memory.
- The native checker no longer holds OpenSSL, which Lean's runtime brought in: 24.5 MB stripped instead of 29.
- Every week, `lake check --paranoid` checks all proofs with independent proof checkers besides Lean's kernel
  (`.github/workflows/proof-checkers.yml`).
- **New certificate kind `linkage-forces`**: velocities, accelerations, pin forces, guide forces and
  motor torque of a planar mechanism (slider-crank, four-bar linkage, several loops) stay within
  limits at every angle of the crank and every speed of a range, from the equations of Newton and
  Euler; the forces are proved to exist and to be unique. New in `Core`: `Poly.Track`, quantities
  followed by polynomials with an error (Taylor models). Python: `linkage_forces_certificate`,
  `linkage_forces`.
- **`linkage`: wanted paths and extreme values.** A point stays within a distance of a path at every
  angle of the crank, also with a place for each angle; the greatest or least value of a limit's
  quantity lies between two numbers and is taken between two angles. Python: `paths` of
  `linkage_certificate`, `path_distance`.
- **`linkage`: tolerances.** Links, pivots, pins of the crank and guides may have a `tolerance`: one
  certificate then proves that every mechanism within the tolerances turns, without a singular
  position and within every limit. Certificates without tolerances keep their meaning. Python:
  `linkage_variant` gives one mechanism within the tolerances.
- **New certificate kind `linkage`**: a planar mechanism driven by a crank (four-bar linkage,
  slider-crank, several loops) turns without blocking and keeps distances, positions and angles
  within limits at every angle of the crank, on one continuous branch without a singular position.
  New in `Core`: `Equations.Tube`, one solution in a tube around an approximate one. Python:
  `linkage_certificate`, `linkage_positions`.
- **`manufactured-solution`**: a new kind for code verification by the method of manufactured
  solutions. The certificate gives a linear differential operator with polynomial coefficients
  (terms `coefficient`, `derivative`), a polynomial solution and the source term given to the
  code, in any number of variables; the checker differentiates the solution itself and proves
  `L u = f` coefficient by coefficient, so a source with a sign error is refused. Optional:
  Dirichlet, Neumann and Robin data on faces of a box (`box`, `boundary`), proved as identities
  on each face, and mesh studies (`convergence`) checked by the `order-of-accuracy` function.
  Proved: the formal partial derivative of a polynomial is the derivative of its values
  (`Manufactured.hasDerivAt_ev_update`, `Manufactured.multiDeriv_ev`), hence
  `(L u)(x) = f(x)` at every real point (`Manufactured.Solves.eq`,
  `Cert.VerifiedManufacturedSolution.solves_eq`, `boundary_eq`, `order_mem`). New module
  `Englib.Core.Verification.Manufactured`. Python: `manufactured_source`,
  `manufactured_boundary`, `manufactured_solution_certificate`, `poly_derivative`,
  `poly_product`, `poly_restriction`, `poly_value` (`englib_cert.manufactured`); example
  `examples/python/manufactured_solution.py`.
- MATLAB and Octave: `englib.require(certificate)` stops with an error unless a certificate (a
  struct, a file or a folder of stored proofs) is proved, `englib.check` gives the answer, and
  `englib.loadProof` reads a [stored proof](docs/stored-proofs.md) and gives a guarded function
  that only runs inside the proved ranges. They need no Python. Errors have the identifiers
  `englib:NotProven`, `englib:Disproved`, `englib:OutsideProof`, `englib:StaleProof`,
  `englib:CheckerMissing` and `englib:InvalidInput`. The checks of ordinary results
  (`englib.solve`, `englib.within`, …) work as before, with longer help, a check of their arguments
  and options, and formulas as anonymous functions. What changed for old code: a formula that is
  shown to break its limit now raises `englib:Disproved`, not `englib:NotProven`; a wrong request
  raises `englib:InvalidInput`, also with `'strict', false`; a missing Python raises
  `englib:CheckerMissing`, not `englib:bridge`; and the internal functions `englib.call`, `encode`,
  `options`, `rows` and `show` are gone from the package's own names. Tested with Octave 8.4
  and MATLAB R2021a, R2023b and R2026b.
- Prepared, not published: a MATLAB toolbox and an Octave package (`packages/stage_matlab.py`), with
  `englib.setup`, which downloads the checker of the release when the user asks for it.
- Fortran (`englib.f90`): `call require(certificate)` stops the program unless a certificate is
  proved, and a `type(proof)` reads a stored proof and checks the inputs of each call (`require`,
  `covers`; numbers, arrays and matrices of real32 and real64). With `stat` and `errmsg` they return
  instead of stopping.
- `python -m englib` answers with `failure` and, for a formula that breaks its limit,
  `counterexample`. In Python too, the environment variable `ENGLIB_CHECK` now names the checker.
- A guide for mechanics, [`docs/mechanics.md`](docs/mechanics.md), for people who do not know Lean: strength, fatigue, contact,
  vibration, spinning shafts, mechanisms and finite elements. Each subject starts with an example solved by hand. Also as a PDF,
  with slides.
- **`mesh-quality`**: no element of a mesh is inverted, and its angles (dihedral angles for
  tetrahedra) and edges are within the claimed bounds.
  - Shapes: triangles, bilinear quadrilaterals and tetrahedra.
  - Proved: a quadrilateral whose Jacobian is positive at its four corners has a positive
    Jacobian everywhere, being the bilinear interpolation of its corner values.
  - Angles are claimed in degrees and tested exactly, by squaring, against proved bounds on
    `cos`.
  - Speed: each element is scaled to integers by a common denominator of its corners, so
    binary64 coordinates cost little. One million triangles with both angle claims take about
    1 minute of CPU time (`Core.FiniteElement.Quality`).
  - Python: `mesh_quality_certificate` and `mesh_measures`; example `mesh_quality.py`.
- **Formats of machine learning** (`Englib.Core.Float`):
  - `bfloat16`, plus `e5m2` and `e4m3` from the OCP 8-bit Floating Point Specification (OFP8),
    Revision 1.0.
  - E4M3 rounds like a 4-bit binary format with emin −6, with its range cut at 448.
    `rounds_e4m3` proves that rounding meets its error model and stays at most 448 when `|x|` is.
  - `decodeE4M3_spec` proves that every E4M3 code decodes to a number of the format.
  - `float-error-bound` accepts `bfloat16` and `e5m2`.
- **Mixed precision in `relu-float-bounds`**, as accelerators run networks:
  - `"products"` takes `"exact"` or a format; `"format"` is the format of the sums.
  - `"output"` rounds each layer's output to a format, such as `binary16` or `e4m3`.
  - The model (`NeuralNet.Prec`) and its proof cover every combination. With one format the
    bounds are as before.
  - New examples:
    - tensor-core inference: exact products, `binary32` sums, `binary16` outputs;
    - outputs stored in `e4m3`;
    - refused: a claim too tight for the tensor-core run, and sums in `e4m3`.
- **Arrays in files**: the types `bfloat16`, `float8_e5m2` and `float8_e4m3fn`, named as in
  `ml_dtypes`, are read exactly from raw files or from NumPy files of a void type.
- **Machine learning: the complete guide** (`docs/machine-learning.md`, on the website and as a PDF for
  a reMarkable 2): the three proof methods worked out by hand on a tiny network, one pump monitor
  followed through the checks in Python, the theory, how to read the Lean, the theorems, the limits
  and the state of the art, with 37 drawings. `scripts/check_ml_guide.py` runs its Python and compares
  its Lean code and figures with the repository; `scripts/build_guide_pdf.py` makes the PDF.
- **Slides on machine learning** rewritten for the twenty-five checks, with a drawing of the guide on each
  slide (`scripts/slide_figures.sh` turns them into PDF files for Beamer).
- **`mode-residuals`**: natural frequencies enclosed from computed mode shapes, for models with
  lumped masses.
  - Proved in `Core.Modes.Residual` (Weinstein's bound): with the residual
    `r = K v − μ M v`, some mode has `(λ − μ)² vᵀ M v ≤ rᵀ M⁻¹ r`.
  - The checker computes `r` exactly in one pass over the stiffness and solves no eigenvalue
    problem. It proves that each range holds a frequency, not which one (`mode-frequencies`
    proves the number).
  - Python: `mode_residuals_certificate`, `mode_range`, `residual_sums`; example
    `mode_residuals.py` (a clamped plate, its four lowest frequencies to 6 significant
    digits).
- **New kind `net-graph-deployed`** (`Englib.Core.NeuralNet.GraphDeployed`): the claims of `net-graph-proof` on the
  outputs of a network graph **as run in floating point**, for every rounding of the model and every order of
  the sums. The rounding error of each operation is carried back with the claim (`GraphProof.errCost_le`,
  `run_float`, `soundF_all`, `soundF_any`; `Cert.VerifiedGraphDeployed.holds`, `holds_any`). Python:
  `net_graph_deployed_certificate`; example `examples/python/cnn_deployed.py`.
- `net-graph-proof`: the boxes of the affine maps are computed in integers on a grid
  (`GraphProof.affineBounds`); one proof covers exact and rounded arithmetic (`GraphProof.Run`,
  `checkWith_sound`). `Rounded.neuron_errA`: the error of a row from any bound on the size of its terms.
- **Network graphs run in floating point** (`net-graph-float-bounds`): the graphs of
  `net-graph-bounds` (convolutions, batch normalisations, residual sums, max pooling, leaky ReLU)
  with the precisions of `relu-float-bounds` (`format`, `products`, `output`, `subnormals`).
  Affine rows are summed in any order, sums and leaky ReLU products rounded (in `format`,
  then in `output`), ReLU and pooling exact. The sigmoid, tanh and softmax are refused: no
  proved floating-point model.
- Proved: every input in the box gives, for every rounding allowed and every order of the sums,
  outputs in the claimed box (`Englib/Core/NeuralNet/GraphFloat.lean`).
- Python: `englib_cert.neural_net_graph_float`; example `examples/python/residual_graph_float.py`
  (a residual CNN in binary16, whose exact-arithmetic bounds are refused).
- **Smooth activations in floating point with a declared library accuracy**
  (`net-graph-float-bounds`, new optional field `library`: `exp`, `sigmoid`, `tanh`,
  `subtractMax`). The sigmoid (`1 / (1 + e^(−x))` or a library sigmoid), tanh and softmax
  (largest input subtracted, exponentials summed in any order, each divided by the sum) are
  accepted when the certificate declares the accuracy of the library's functions, in unit
  roundoffs of `format`; without it they are refused as before. Proved: every input in the box
  gives outputs in the claimed box **if the library meets the declared accuracy**, an
  assumption that is part of the model and that the report states (`NeuralNet.Lib`,
  `NeuralNet.sig_bound`, `NeuralNet.tanh_bound`, `NeuralNet.soft_mem`). The Lean functions and
  theorems of `Core.NeuralNet.GraphFloat` take the library as a new argument.
- Python: `library` argument of `graph_float_bounds`, `graph_float_eval` and
  `net_graph_float_bounds_certificate`; example `examples/python/softmax_classifier_float.py`
  (a small classifier with a softmax in binary32).
- **Network graphs: leaky ReLU of any slope, max pooling over groups** (`net-graph-bounds`,
  `net-graph-slopes`). `leakyRelu` now takes any fraction as `slope`: above 1 it is still
  increasing; below 0 (a learned parametric slope, or `|x|` for −1) it is not monotone, and is
  bounded by its least value, at an end or at its kink 0, and its greatest, at an end
  (`NeuralNet.leakyLo`, `NeuralNet.leakyHi`, proved by `NeuralNet.leaky_mem`); its slopes lie
  between the slope and 1 (`NeuralNet.leaky_slope`, any slope). New operations: `maxpool`, the
  maximum over each of the given `groups` of indices of its input (pooling of any shape, or the
  maximum of several entries), and `globalMaxPool`, the maximum of each of `channels` equal
  blocks. Old certificates keep their meaning and their bounds.
- Python: `graph_bounds`, `graph_eval`, `graph_slopes` read the new operations and slopes.
  Example: `examples/python/leaky_maxpool_graph.py`.
- **New kind `net-graph-proof`** (`Englib.Core.NeuralNet.GraphProof`): linear claims on the outputs of a network
  graph (convolutions, batch normalisations, residual connections, max pooling, ReLU and leaky ReLU, sigmoid,
  tanh, softmax by its range) for every real input of a box, by case splits and backward linear bounds that
  the checker computes. `GraphProof.goBack_le`, `leakyConst_le`, `maxConst_le`, `sound_all`, `sound_any`;
  `Cert.VerifiedGraphProof.holds`, `holds_any`. Python: `net_graph_proof_certificate`; example
  `examples/python/cnn_proof.py` (a network read from ONNX).
- **New kind `net-graph-bounds`** (`Englib.Core.NeuralNet.Graph`): output bounds for networks
  given as graphs of operations. It covers dense and sparse layers, 2-D convolutions with stride
  and padding, per-channel scales (batch normalisation at inference), ReLU, leaky ReLU,
  residual sums, 2-D max pooling, sigmoid, tanh and softmax.
- The network means its value over the real numbers. `e^x` is enclosed through
  `Core.Elementary.Exp`, and `tanh x = 2σ(2x) − 1` is proved.
- A margin between class scores is one more node, so the kind also shows robustness to a
  bounded perturbation of an input. Work is linear in the number of weights.
- Python: `graph_bounds`, `graph_eval` and `net_graph_bounds_certificate`.
- New example `examples/python/residual_cnn.py`: a small residual CNN, robust within 1/100 of
  an image.
- New example `examples/python/softmax_classifier.py`: a tanh-sigmoid-softmax classifier whose
  class 0 probability stays above 0.973 under a measurement error of 1/20.
- **New kind `net-graph-slopes`** (`Englib.Core.NeuralNet.Slope`): monotonicity and Lipschitz
  bounds of network graphs over a box. Interval bounds on the slopes (difference quotients) are
  propagated through affine maps, sums, ReLU, leaky ReLU, sigmoid, tanh and max pooling.
- Proved: for any two real inputs of the box, each output changes by a sum of slopes within the
  computed intervals times the changes of the inputs. The sigmoid's slope of at most 1/4 is
  proved by the mean value theorem.
- Python: `graph_slopes` and `net_graph_slopes_certificate`.
- New example `examples/python/monotone_surrogate.py`: a heat-loss surrogate that grows with
  the temperature difference and the wind and falls with the insulation thickness.
- **Large networks in less memory and time** (`net-graph-proof`, `net-graph-deployed`,
  `onnx-vnnlib-proof`): rows with the same weights or the same entries share them (`Core.Share`), so a
  convolution keeps its kernel and not its expanded rows; the bounds of a convolution are found
  together for entries at the same place of the image, so that a backward pass crosses only the part of
  the image that they see; and arrays of fractions are read straight into numbers. A residual network
  with 13,312 ReLUs takes a third of the time and under 40 % of the memory. The answers are the same.
- **`relu-proof` and `vnnlib-proof` in sweeps too** (`Core.NeuralNet.ReluGraph`): a proof with backward
  bounds is first checked as that of a graph, with many bounds at once (about 40 times less time for 6 layers
  of 256 neurons); what that does not take or does not prove is checked as before, so nothing is refused.
- **Nonlinear plants in `neural-loop`**: `plant` gives the next state of the plant as operations of a network graph
  (products of states, sines, exponentials, reciprocals), after the controller in the same graph
  (`Control.NeuralLoop.Plant.stays`). Old certificates are read as before.
- **Differential equations in `neural-loop`, at every real time**: with `period`, `plant` is the speed of the state,
  and the command of each sample is held until the next one. The state is proved to stay in the regions between the
  samples too, with the error of the discrete step counted and a disturbance that may change at every instant
  (`Control.NeuralLoop.Flow.stays`, `limits`).
- **`Core.NeuralNet.Tangent`**: the slope of a network graph along a motion of its input, written as more operations
  of the graph, with the proof that it is the derivative (`Tangent.go_spec`).
- Examples: `neural_pendulum_instant.py` (a pendulum with its true sine) and `neural_vehicle.py` (a vehicle in its
  lane, with products of states).
- **New kind `neural-loop`** (`Englib.Control.NeuralLoop`): a linear plant steered by a neural network stays in a
  chain of regions at every step, for ever, whatever the disturbance, the error of the command and the error of the
  measured state within their bounds. `NeuralLoop.gEval_ops` (a step of the loop is a network graph), `step_mem`,
  `stays`, `limits`; `Cert.VerifiedNeuralLoop.stays`, `limits_hold`. Python: `neural_loop_certificate`,
  `neural_loop_regions`; example `examples/python/neural_pendulum.py`, an inverted pendulum.
- **Arrays from `.npy` and raw files are read in binary form.** A referenced array is no longer
  written out as JSON text and parsed again. It stays a view of the file's bytes (`Json.blob`),
  and its elements are read one at a time straight into the numbers a kind keeps. Kinds now
  take the certificate's JSON value (`KindCheck.json`, `verify…OfJson`). The meaning of every
  kind is unchanged.
  On a certificate with 377 228 stiffness entries in `.npy` files, the checker's peak memory
  falls from 141 MB to 87 MB, at the same CPU time. The `explicit-step` example has a variant
  with its arrays in NumPy files.
- **Arrays in `.npy` files from every language.** The C++, Rust, Java, TypeScript and Fortran
  helpers write `float64` and `int64` arrays (one or two dimensions) to NumPy files and return
  the reference with its SHA-256 (`array_file`, `int_array_file`, `arrayFile`; SHA-256 from
  the standard library, or written out after FIPS 180-4 in C++, Rust and Fortran), and check
  certificates written to a folder (`check_files`). Python: `with_array_files(cert, folder)`
  moves every large array of any certificate to files, when a binary file holds its numbers
  exactly.
- **ONNX reader** (`englib_cert.onnx_nodes`): reads an ONNX file into the nodes of
  `net-graph-bounds` and `net-graph-slopes`. It decodes the protobuf itself, so it needs no
  `onnx` package.
- It takes `Gemm`, `MatMul`, `Conv`, `BatchNormalization` (folded in binary64), ReLU, leaky
  ReLU, sigmoid, tanh, softmax, `Add`, `Sub` and `Mul` by constants, `MaxPool`, `Flatten`,
  `Reshape`, `Identity` and `Dropout`.
- Weights in float32, float64, float16 or bfloat16 become exact fractions. Tested against the
  ONNX reference evaluator.
- New example `examples/python/onnx_import.py` with a small residual CNN
  (`examples/models/small_cnn.onnx`).
- **ONNX files read by the checker** (`onnx-vnnlib-proof`): the certificate names the ONNX files of one or
  several networks and a VNN-LIB file, with their SHA-256, and a proof that no input meets the query.
  Nothing between the files and the verdict has to be trusted. `Englib.Core.NeuralNet.OnnxFile` reads the
  wire format of Protocol Buffers and 29 operators (operator sets 7 to 28), and refuses anything else by the
  name of the operator and of the attribute; the weights have the exact values of their bytes
  (`floats_spec`). `Englib.Core.NeuralNet.Onnx` gives the operators their meaning over the real numbers
  (Gemm, Conv with strides, dilations, groups and padding, broadcasting, pooling, …) and proves that the
  network graphs of the checks compute it (`run_eq`), also with several networks side by side
  (`graphOf_eval`). `Englib.Core.NeuralNet.GraphVnnlib` proves the step from the assertions to the proof
  trees over the real numbers (`unsat_sound`).
- **VNN-LIB 2.0** (arXiv:2605.07451): networks declared in the query, several inputs and outputs, inner tensors,
  `equal-to` and `isomorphic-to`. Two networks that read the same input are bounded together. A query on
  floating-point types gets the verdict `unsat-over-reals`.
- Producer `onnx_vnnlib_proof_certificate`, with a search that halves the box of the inputs, many boxes at a
  time, for networks with few inputs. Example `examples/python/onnx_vnnlib_property.py`; page
  `docs/kinds/onnx-vnnlib-proof.md`.
- A reference to a `.onnx` or `.vnnlib` file needs neither `dtype` nor `shape`: it stands for the bytes of
  the file.
- **More answers on the competition's queries** (`onnx-vnnlib-proof`): 396 of the 431 instances tried of the
  2026 competition get a proof or a solution in 120 s of CPU time each, in place of 364. The search bounds
  weighted sums of the claims, chooses the input to halve with quick bounds and never the same one without
  end, and splits on neurons for many boxes at once. It looks for solutions with random inputs, ever nearer to the
  best ones, near the boxes that resist, and among the corners of the box. For small networks it finds the best
  slopes by linear programming (with scipy); `net_graph_proof_certificate` uses this too.
- **Proofs from another verifier**: `verifier_hints` turns the list of the cases that a verifier proved into the
  `hints` of the producers. Tried with α,β-CROWN 0.8.1: `examples/python/recorders/record_abcrown.py` records its
  cases, and `examples/python/verifier_hints.py` checks a recorded run.
- The results on the competition's instances are compared with those that its organisers publish.
- **New kind `optimal-design`** (`Englib.Core.Experiment.Optimal`): how far a plan of tests is from the best one for a
  linear model with polynomial terms, on a list of points or on a whole box. Proved: no plan on the domain, whatever its
  points and shares, has an information matrix with a greater determinant than the efficiency allows
  (`Cert.VerifiedOptimal.det_le`), and the same for the greatest variance of the fitted value (`spread_le`,
  `exists_spread_ge`): the useful half of the equivalence theorem of Kiefer and Wolfowitz, with the exact bound
  `p / d` in place of the exponential one. New reusable check that a polynomial is not negative on a box, by the signs of
  its Bernstein coefficients (`Optimal.nonnegOn_sound`).
- Python: `optimal_plan`, `optimal_design_certificate`, `relative_efficiency`, `quadratic_model`. Example:
  `examples/python/optimal_design.py`.
- **Stored proofs in C++, Rust, Java and TypeScript/JavaScript** ([other languages](docs/other-languages.md)): a
  program loads a proof that was made once with Python, and guards its function with it, so that the function
  runs only inside the proved ranges. It needs no Python, and in the mode `stored` no checker. Each language has its
  own form: any callable and `std::vector` in C++, tuples, slices and the trait `Inputs` in Rust, records in Java,
  typed names in TypeScript. The inputs are compared exactly, after rounding to the type that the function reads.
- One call that fails unless a certificate is proved: `englib::require` (C++), `require` (Rust, Java),
  `assertProved` (TypeScript). The failures are told apart: not proved, outside the proof, stale proof, checker
  missing. Code that caught the older, general errors of these languages still works.
- One call for a test that proves every stored proof of a folder again: `require_proofs`, `requireProofs`,
  `assertProofs`, and `englib_test_proofs` in CMake.
- Certificates can be written from `std::vector` and other lists (C++), arrays and slices (Rust), primitive arrays
  and records (Java), and typed arrays (TypeScript, where they were written as objects before). C++ refuses an
  integer above 2^63 − 1, which it wrote as a negative number before.
- **Water networks checked about 50 times faster** (`pipe-network`): 40,000 pipes take 1 s of CPU time instead of 51 s. Two
  checks looked for each pipe in the list of all pipes; the answers are the same.
- **The pressure at the nodes of a water network** (`pipe-network`): with `elevations` and `minPressureHead`,
  `maxPressureHead` or both (one number, or one entry per node), the checker proves that the network has exactly one
  exact steady state and that its pressure heads `H − z` keep the limits. The certified heads are within (junctions ×
  tolerance) of the exact ones (`PipeNetwork.SteadyState.head_dist_le`, `PipeNetwork.exists_steadyState`), and that is
  taken off the margin. A refusal names the node and the missing pressure. New verdict `pressure-ok`; certificates
  without these fields keep their answers.
- **`quantized-net-gap`: integer networks with convolutions.** A certificate may now have `nodes`, the integer
  network graph of `quantized-graph-proof`, in place of `layers`, with the original network and the scales of the
  tensors that both compute. The checker bounds the gap between the two at every real input of a box, with the
  rounding of the input and of each requantisation, saturation, average pooling and additions with different
  scales (`QuantGapGraph.near`). `margins` bound what one class gains on another: where the original prefers a
  class by more, so does the integer network (`QuantGapGraph.lt_of_margin`), to be combined with
  `net-graph-proof`. Old certificates are unchanged. Python: `quantized_graph_gap_certificate`,
  `quantized_graph_gap`; `quantize_graph` also gives the `reference` and the `tensors`.
- **`quantized-graph-proof`: the rounding rules compared with the runtimes**, ONNX Runtime 1.20.1, TensorFlow Lite 2.18.0,
  LiteRT 1.2.0 and CMSIS-NN 7.0.0, on an x86-64 processor. All rules agree with the reference kernels that they
  describe. New rule `litert-xnnpack-float32-2.18`, for the kernels that LiteRT uses by default, which do not round
  as the reference ones do. The page of the kind lists what agrees and what does not.
- **New kind `quantized-graph-proof`** (`Englib.Core.NeuralNet.IntGraph`): linear claims on the integer outputs of an
  8-bit network with convolutions, depthwise convolutions, dense layers, residual additions, max and average pooling,
  and fused ReLU or ReLU6, for every integer input of a box. The proof goes back through lines with case splits, in
  integers only; no 32-bit accumulator can overflow. `IntGraph.sound`, `check_fits`, `goBack_le`, `convRow_sum`;
  `Cert.VerifiedIntGraph.holds`, `fits`, `samples_eq`. A certificate may hold outputs recorded on the device, which the
  checker reproduces.
- **Requantisation rules as named, versioned laws** (`Englib.Core.NeuralNet.Requant`): ONNX `QLinearConv` and
  `QLinearMatMul`, the portable kernel of ONNX Runtime, LiteRT (TensorFlow Lite) and CMSIS-NN with one or two roundings,
  and the average pooling of LiteRT. Every law is monotone (`Law.run_mono`) and within a bound of its real factor
  (`Law.near`); CMSIS-NN and LiteRT give the same integers (`cmsisDouble_eq`, `cmsisSingle_eq`).
- Python: `quantized_graph_proof_certificate`, `quantize_graph`, `int_graph_eval`, `requantize`,
  `fixed_point_multiplier`; example `examples/python/integer_cnn.py`.
- **New kind `quantized-net-gap`** (`Englib.Core.NeuralNet.QuantGap`): for every input of a box,
  the distance between a quantised network run in integer arithmetic (the layers of
  `quantized-net-bounds`), its output dequantised, and its reference network with rational
  weights (`reference`, usually the float network before quantisation), output by output (field
  `gap`). The input is quantised with the network's rounding (`inputScale`, `inputZero`,
  `inputMin`, `inputMax`); each layer has the scale of its output (`outputScales`). The checker
  propagates exact intervals and gaps, counting the quantisation of the weights, the rounding of
  each requantisation and the saturation of the clamps, and refuses an accumulator that may
  overflow. `NeuralNet.qgGaps_near`, `NeuralNet.quant_near_of_cells`, `NeuralNet.accFits_of` and
  `Cert.VerifiedQuantGap.near`. Python: `quantize_input`, `dequantized_eval`,
  `quantized_net_gap`, `quantized_net_gap_certificate` (`englib_cert.neural_net_quant_gap`);
  example `examples/python/quantized_net_gap.py`.
- **New kind `quantized-net-bounds`** (`Englib.Core.NeuralNet.Quantized`): output bounds for an
  8-bit quantised network run in integer arithmetic. It covers zero points, fixed-point
  multipliers per row and fused ReLU clamps, with six rounding rules (`QRound`).
- Integer arithmetic is exact, so the bounds are about the deployed network. The checker also
  refuses an accumulator that may overflow its bits (32 by default), in any order of its sum.
- Python: `quantize_layer`, `quantized_bounds`, `quantized_eval` and
  `quantized_net_bounds_certificate`.
- New example `examples/python/quantized_net.py`: an int8 network 2-32-32-1. Refused: a tighter
  claim, and 16-bit accumulators.
- **Bibliography checked**: every entry of `docs/references.bib` was compared with its DOI record, arXiv or the
  publisher; one wrong title corrected, missing authors, volumes, pages and DOIs added, four preprints replaced by their
  published versions. `scripts/check_references.py` repeats the comparison, also for the DOIs and arXiv numbers in the
  documents.
- The paper no longer points to 16 works that are not in the bibliography (they showed as "?").
- **New kind `relu-deployed`** (`Englib.Core.NeuralNet.Deployed`): linear claims on the outputs of a ReLU
  network **as it runs**, in floating point (any order of the sums) or in integers, for every input of
  a box. One certificate holds the proof tree of `relu-proof` and the gaps of `relu-float-gap` or
  `quantized-net-gap`; the checker lowers each bound by the gaps and proves the stricter claim on the
  exact network. `NeuralNet.Deployed.claims_of_near`, `Cert.VerifiedReluDeployed.holds`, `holds_any`.
  Python: `relu_deployed_certificate`; example `examples/python/deployed_network.py`.
- **`relu-equivalence`**: a new kind bounding, for every input of a box, the distance between
  the outputs of two ReLU networks of the same shape in exact arithmetic (fields `layers`,
  `layers2`, `gap`): a network and its pruned copy, its copy with rounded weights, or its
  rewriting by an exporter. A layer of the first network may have an affine map per output
  (`scale`, `shift`: a batch normalisation at inference), which the checker fuses exactly, so the
  fusion of a normalisation into a dense layer is proved with gap 0. `NeuralNet.eval_near_gapsE`,
  `NeuralNet.evalP_eq_eval`, `NeuralNet.evalP_near_of_cellsE` (`Englib.Core.NeuralNet.Equiv`)
  and `Cert.VerifiedReluEquivalence.near`. Python: `relu_equivalence`,
  `relu_equivalence_certificate`, `prune_layers`, `round_layers`, `batch_norm_affine`,
  `fuse_layers` (`englib_cert.neural_net_equiv`); example `examples/python/relu_equivalence.py`.
- **Tighter `relu-float-gap`**: the rounding of a row's sums is bounded with the larger of the
  totals of its positive and of its negative terms instead of their sum
  (`NeuralNet.tsum_errPN`: every partial sum, in any order, is at most that in magnitude). The
  values as run are also kept in a propagated box, at least `0` after ReLU, and after ReLU a gap
  is at most the larger upper bound of the two values. On the example network in `binary16` the
  proved gap drops by about a quarter (from 56 to 41 times the largest gap seen at random
  inputs). Every gap is at most the earlier one, so certificates accepted before still are
  (checked by the tests, not a Lean theorem).
- New example: `valid_relu_float_gap_binary16_tighter.json`, a gap the earlier checker refused.
- **`relu-float-gap`**: a new kind bounding, for every input of a box, the distance between a
  ReLU network run in floating point (the formats, mixed precision and flushing of
  `relu-float-bounds`, sums in any order) and the same network in exact arithmetic at the same
  input, output by output (field `gap`). The checker propagates exact intervals and gaps; ReLU
  removes the gap of a row that stays below zero. `NeuralNet.evalF_near_gaps`,
  `NeuralNet.evalF_near_of_cells` (`Englib.Core.NeuralNet.FloatGap`) and
  `Cert.VerifiedReluFloatGap.near`. Python: `relu_float_gap`, `relu_float_gap_certificate`
  (`englib_cert.neural_net_float_gap`); example `examples/python/relu_float_gap.py`.
- `relu-proof`: `anyOf`, a list of claims `inputs · x + objective · y ≤ bound` (`<` with `strict`) of
  which every input must meet **at least one**, in place of `objective`, `bound` and `claims`. The
  proof is by contradiction: leaves and lemmas may suppose that every claim is broken (fact
  `[5, 0, i]`). Theorems `Farkas.sound_any`, `Cert.VerifiedReluProof.holds_any` and
  `Cert.VerifiedReluProof.unsafe_empty`. Python: `relu_proof_certificate(any_of=...)`, and
  `ReluCounterexample` (a `ValueError`) with the exact input when what is asked is false.
  Certificates written before are accepted as before. For users of the Lean library:
  `Farkas.claims` is empty for a query with claims `any`, so `VerifiedReluProof.holds` says
  nothing about those; `holds_any` does.
- `relu-proof`: a refusal because the multipliers do not suffice is `"not-proved"` in
  `englib-check --json`.
- **`relu-proof` on polytopes, with several claims**: the input set may be the box cut by linear
  constraints `a · x ≤ b` (new optional field `inputConstraints`), and a certificate may prove
  several linear claims on the output at once (new optional field `claims`, a conjunction, such
  as "output 0 is the largest"). Leaves and lemmas may use the input constraints as facts
  (`[4, 0, i]`, multiplier at least 0); with several claims a leaf gives the multipliers of each
  (`leaves`). Old certificates keep their meaning.
- `Farkas.sound_all`: if the check passes, every input of the box that meets the constraints
  meets every claim. `Cert.VerifiedReluProof.holds` now takes the input constraints and gives
  every claim.
- Python: `relu_proof_certificate` takes `claims` and `input_constraints`; with constraints it
  first proves, as lemmas, the bounds they give to the inputs and to the first layer.
- Roadmap: the verification and validation methods to add, shared and by field, and a plan for
  machine learning in five parts (what the network computes, the deployed arithmetic,
  statistical claims on data, the training, the system around the model), with an order of work.
- **Shakedown** (`shakedown`, `Core.Structure.Shakedown`): does a ductile structure settle when its loads
  and temperatures vary again and again in a range? Melan's static theorem is proved for discrete
  structures in real time, with a bound of the total plastic work of every history; Koiter's bound
  too, and that beyond it the plastic flow never ends (verdict `no-shakedown`, bad news). Trusses,
  frames and discretised bodies with linear limits.
- Python: `shakedown_certificate`, `shakedown_factor`, `truss_parts` and `frame_parts`. Examples: two bars
  heated again and again, solved by hand, and a portal frame.
- **`conformal-shift-monitor`**: a new kind for a model in service: from the scores of reference
  items and of the items met in service, whether an alarm for a change is due and at which item.
  The betting rule (`restarting-ranks-v1`) is named and fixed, and the checker computes every
  rank, bet and wealth itself. Proved: for exchangeable items the probability that the rule
  *ever* raises an alarm is at most `risk` (`Cert.VerifiedShiftMonitor.false_alarm`), from
  Ville's inequality for ranks (`ShiftMonitor.mul_measure_raised_le`), with ties and rounding
  included. New modules `Core.Statistics.ShiftMonitor` and `Core.RankTree` (the rank of each item
  of a log among the earlier ones in near-linear time). Python: `ShiftMonitor` (item by item, in
  service), `shift_monitor_certificate`; example `examples/python/shift_monitor.py`.
- `net-graph-proof`, `net-graph-deployed`: **lines for the sigmoid and tanh** (`Englib.Core.NeuralNet.SmoothLine`:
  `sigConst_le`, `sigLines_mem`, `tanhLines_mem`), computed again at each split and in each narrowed box. The
  producer splits them, and halves the input box of networks with few inputs. The cases of a proof are checked on
  several cores.
- `Englib.Core.Elementary.ExpInt`: bounds of `e^q` in integer arithmetic, within about `10⁻²⁷` of the value
  (`expLo_le`, `le_expHi`), used by every kind on network graphs.
- **New kind `smoothing-radius`** (`Englib.Core.Statistics.Smoothing`): randomized smoothing. From the answers of a
  classifier of any size to noisy copies of an input, a radius within which its most frequent answer cannot change,
  at a confidence. `Smoothing.stdGaussian_shift_ge` (a set keeps the probability of a half-space when the Gaussian
  is shifted, in any finite dimension), `half_lt_prob`, `Phi_le_PhiUp`; `Cert.VerifiedSmoothing.needs`, `rejects`.
  Python: `smoothing_radius_certificate`, `smoothing_counts`; example `examples/python/smoothed_classifier.py`.
- `error-rate-bound`: above 2000 items, the binomial tail is bounded in integers (`Statistics.cdf_le_binomCdfUp`):
  100,000 items take 0.03 s instead of minutes.
- **New kind `stress-field`**: the stresses of a finite element result (three dimensions or plane, in NumPy
  files) against von Mises, Tresca, the greatest and least principal stress, or Drucker–Prager, at
  every point and **for every value of the load factors in their ranges**. The answer gives the
  peak, its point and its factors; a refusal gives the worst point and how many are above the limit.
  Python: `stress_field_certificate`, `stress_field_peak`.
- The `summary` of the checker's JSON answers no longer ends with a bracket that was never opened.
- **New kind `tree-ensemble-proof`** (`Englib.Core.TreeEnsemble`): what a decision tree, a random forest or a
  gradient-boosted ensemble does for every input of a box, with missing values if they may occur. It proves linear
  claims on the outputs, one output always above another ("class A always wins"), and trends ("raising input `j`
  never lowers the output"), for exact sums or for the sums as a program computes them in `binary32` or `binary64`.
  `Cert.VerifiedTreeEnsemble.claims_hold`, `above_holds`, `trends_hold`, `trends_run`.
- The proof of a claim is a tree of splits of the box. A trend is proved one threshold at a time, with only the
  trees that test it; when each tree follows the trend, as with monotone constraints, no proof is needed and the
  trend also holds after rounding (`trends_monotone`).
- Python: `read_xgboost` and `read_lightgbm` read the model files of the two libraries (without needing them),
  `tree_ensemble_bound` finds the largest output in a box, `tree_ensemble_proof_certificate` writes the
  certificate or raises `TreeCounterexample` with an input that breaks the claim. Example:
  `examples/python/tree_ensemble.py`.
- **`vnnlib-proof`**: a VNN-LIB query is `unsat` for a dense ReLU network. The certificate holds the
  text of the file, the network and a proof for each disjunct; the checker reads the text itself, and
  the step from the assertions as written to the proof trees of `relu-proof` is proved
  (`Core.NeuralNet.Vnnlib`: `Formula.Holds`, `dnf_sound`, `unsat_sound`; theorem
  `Cert.VerifiedVnnlib.unsat`). Python: `vnnlib_proof_certificate`.
- **VNN-LIB properties**: a reader of the property format of the neural-network verification
  competition (`englib_cert.vnnlib`; the version 1 form: `declare-const X_i`/`Y_j Real`,
  `assert` with `and`, `or` and comparisons of linear terms; exact decimals; errors with the
  line for what is not taken). `vnnlib_proof_certificate` turns a property and a dense ReLU
  network into a `vnnlib-proof` certificate, or raises a counterexample checked in exact arithmetic.
  Page `docs/vnnlib.md`, example `examples/python/vnnlib_property.py`, tests
  `python/tests/test_vnnlib.py`.

## [0.9.4] - 2026-12-23

- New kind `failure-probability-bound`: `n` independent trials with `k` failures show, at
  confidence `1 − α`, that the failure probability is at most a bound (the one-sided
  Clopper–Pearson bound; with no failure, the zero-failure test). Proved for every failure
  probability beyond the bound, on Mathlib's binomial distribution, from a new shared module
  `Englib.Core.Statistics.Binomial`: exact binomial tails and the proof that they decrease as
  the failure probability grows. The `sampling` kind now uses the same module.
- New kind `failure-rate-bound`: `k` failures in an exposure (hours, kilometres, demands) show,
  at confidence `1 − α`, that a constant failure rate is at most a bound (a lower bound on the
  MTBF). Proved for every rate beyond the bound, on Mathlib's Poisson distribution, from a new
  shared module `Englib.Core.Statistics.Poisson`: the Poisson tail decreases as the mean grows
  (from its derivative), and `e^{−m}` is bounded with `Core.Elementary.Exp`.
- Capacity design as a hierarchy of strengths. `Core.Reliability.Hierarchy`: fuses with strengths
  and an overstrength factor, protected parts with demands linear in the fuse forces; the check
  `Hierarchy.Design.okB` is sound: every protected part holds whatever the fuses carry up to
  their overstrength (`Design.within_parts`), so the fuses can all reach their strength first
  (`Design.fuses_reach`). The joint check of `frame-ductile` is an instance
  (`Frame.jointDesign_ok`). New kind `capacity-design`. Python: `capacity_design`,
  `capacity_design_certificate`; example `capacity_design.py`.
- Capacity design, exact and with interaction domains: a refused part really fails for some fuse
  forces within the overstrength (`Hierarchy.Design.exists_fails`; the terms of a part list
  their fuses in order, each once); one-sided parts (`"oneSided": true`) make a member's axial
  force and moment stay in a polygon given by its sides (Python: `interaction_parts`).
- New kind `cfg-lr1`: an LR(1) automaton without conflicts (canonical LR(1) or LALR(1), as
  Yacc and Bison build) proves a context-free grammar unambiguous, including the left-recursive
  grammars that `cfg-ll1` refuses (`Englib.Grammar.LR1.unambiguous`, proved by following the
  shift-reduce parser). The checker builds the parsing table and names the conflicts. Python:
  `cfg_lr1_certificate`, `lr1_automaton`, `lr1_conflicts`; example `grammar_lr1_setpoints.py`.
- Citations: code, documentation, schemas, examples and slides cite works that are freely
  available online (open-access papers, public reports, standards by issuer, edition and
  clause); a work that is not is still cited where a constant, rule or data set comes from it
  and no public source gives the same values. Methods keep their usual names. New public
  sources: SAND2007-5948 (`pcmm`), AIAA paper 2010-126 (factors of the grid convergence index),
  SAND2020-3788C (validation comparison), LA-UR-24-32687 (Ergun's constants), the report
  IN-1403 on OSTI (containment tests), NRC ADAMS and Regulatory Guide 1.92 (CQC correlation).
- Breaking: the `rule` values of three kinds are renamed to versioned, neutral names, and the
  old values are refused: `grid-convergence` uses `"gci-v1"`, `pcmm` uses `"pcmm-v1"`, and
  `validation-comparison` uses `"validation-rss-v1"` (root-sum-square) or
  `"validation-conservative-v1"`. The rules themselves are unchanged. In Lean,
  `Validation.Comparison.Aggregation.roache2017` is now `.conservative`.
- C++ and Fortran packages: each GitHub release carries the CMake package
  `englib-cmake-X.Y.Z.tar.gz` (for `FetchContent`), which downloads the native checker of the
  build machine when a project is configured, checks it against the release's SHA-256, and gives
  `englib::check`, `englib::cert` (C++) and `englib::cert_fortran` (Fortran). The Fortran helper
  is also an fpm package (`fpm.toml` at the root, as a git dependency). `englib.hpp` and
  `englib.f90` run the checker named at build time (`ENGLIB_CHECK_PROGRAM`, `built_check`)
  before looking on the PATH.
- New kind `elastic-brick-error`: a bound on the error in energy of a finite element displacement
  for 3D linear elasticity on a solid made of bricks (a linear material per brick, loads per
  volume, fixed parts and tractions on the boundary), from a balanced stress (the constitutive
  relation error; `Englib.ElasBrick.Sol.energy_le`). Python: `elastic_brick_fem`,
  `elastic_brick_error_certificate` (balanced stress from Maxwell stress functions on tricubic
  Hermite bricks), `elastic_isotropic`, `elastic_brick_faces`; example `elastic_block_error.py`.
- New kind `elastic-tri-error`: a bound on the error in energy of a finite element displacement
  for plane elasticity (plane stress or plane strain, a linear material, loads per area, fixed
  parts and pressures and shears on the edge), from a balanced stress (the constitutive relation
  error; `Englib.ElasTri.Sol.energy_le`). Python: `elastic_fem`, `elastic_tri_error_certificate`
  (balanced stress from an Airy stress function on Argyris' element), `elastic_plane_stress`,
  `elastic_plane_strain`; example `elastic_cantilever_error.py`.
- New kind `error-accumulation`: an error carried from step to step of a repeated computation
  (an iteration, a recursion, a time-stepping or feedback loop), amplified by at most `L` and
  increased by at most `δ` per step, stays within a bound over a number of steps, or for ever
  when `L < 1` (`Englib.Core.Accumulation`, `VerifiedErrorAccumulation.le`).
- Evacuation of a building as a flow over time. `Civil.Evacuation`: spaces and one-way links
  with capacities per step and delays; a schedule that takes everyone to a place of safety by
  step `T` (`Evacuation.Building.Evacuates`); the check `Evacuation.Building.evacBQ`, linear in
  the steps times the size of the building, is sound (`evacuates_of_evacBQ`); the places of
  safety then hold everyone (`Evacuates.evacuated`). New kind `evacuation`. Python: `evacuation`
  (the fewest steps, by maximum flows on the time-expanded network), `evacuation_certificate`;
  example `evacuation.py`.
- Networks that survive k failures. `Practice.FailureTolerance`: with `k + 1` routes from a
  source to a target that share no link (no part between the ends), any `k` failed links
  (parts) leave a route; every route uses an element of a cut. New kind `failure-tolerance`
  (the tolerance is exact when a cut of `k + 1` elements is given). Python:
  `failure_tolerance` (unit-capacity maximum flow: routes and a smallest cut),
  `failure_tolerance_certificate`; example `failure_tolerance.py`.
- Faster reading of certificates: the command-line checker finds the kind and the top-level
  fields of a certificate with one quick look (`Englib.Run.scanTop`, no JSON tree) instead of
  two full parses before the check, so each certificate is parsed once instead of three times.
  Verdicts and messages are unchanged.
- `float-error-bound`: algorithm `"cholesky"`, the rounding error of `A x = b` (`A` symmetric
  positive definite) solved by Cholesky's method `A = L Lᵀ`, square roots correctly rounded, and
  the two substitutions, against the exact solution. The exact factors are not fractions: the
  checker follows a reference computation in fractions, rounded to about 64 bits, and adds the
  distance from its solution to the exact one (`Float.cholErrUp_spec`,
  `VerifiedFloatErrorBound.cholesky`).
- New module `Englib.Core.Float.Error`: proved bounds on the rounding errors of common
  algorithms in floating point, on the model of rounding proved for IEEE 754 rounding to
  nearest: sums in any order and grouping (moved from the neural network module, which now uses
  it), sums of rounded terms such as dot products, Horner's rule with or without fused
  multiply-add, and the residual of each step of a triangular solve. `Fmt` (the error model of
  a format: `binary16`, `binary32`, `binary64`) moved from `Englib.NeuralNet` to `Englib.Float`.
- New kind `float-error-bound`: every run of a sum, a dot product or Horner's rule on given
  inputs, in `binary16`, `binary32` or `binary64` rounding to nearest, is within a bound of the
  exact result, whatever the order of the sums and with or without fused multiply-add. The
  checker evaluates the proved a priori bound; it needs no computed result.
- IEEE 754 review: the definitions of `Englib.Core.Float` were checked against the text of
  IEEE 754-2019 (clauses 3.3, 3.6, 4.3, 5.1, 5.4.1, 7.4 and 7.5), and the docstrings now cite
  them without a "to be reviewed" note.
- `float-error-bound` covers more of the arithmetic engineering programs run on:
  - formats `binary128` and `binary64Extended` (the least extended format of `binary64`,
    clause 3.7, as the x87 registers);
  - the field `intermediate`: every operation rounds first in a wider register or accumulator,
    then is stored or not (double rounding, `Fmt.twice`, `Float.rounds_twice`);
  - the field `subnormals: "flush"`: subnormal results flushed to zero, as on DSPs, GPUs and
    code compiled with fast-math options (`Fmt.flush`, `Float.rounds_flush`);
  - `Float.rounds_binary_mono`: a wider format meets the error model of a narrower one.
  The Python producer takes `intermediate` and `subnormals` arguments.
- `float-error-bound` bounds the rounding error of a formula (`algorithm: "formula"`): a program
  of additions, subtractions, products, quotients, fused multiply-adds, square roots and
  negations on given inputs. A step whose operands are exact and whose exact result is a number
  of the format adds no error (every IEEE 754 rounding keeps it, `Float.roundDirRaw_of_isExact`),
  so a subtraction of nearby numbers is seen to be exact; on a needle-like triangle, Kahan's
  formula for the area gets a bound of `5.6e-15` and Heron's `3.2e-6`
  (`Englib.Core.Float.Expr`, `Float.exprErrUp_spec`). The Python producer takes `inputs` and
  `program`.
- `float-error-bound`: algorithm `"recurrence"` with `contractionSteps` `N`, the rounding error
  of a linear loop that contracts only over several steps (an oscillator, a lightly damped
  closed loop), at every step: the checker computes the powers `Aᵖ` up to `A^N` exactly and
  needs only `|A^N|` to contract (`Float.loopErrUp_spec`, `VerifiedFloatErrorBound.loop`). The
  Python producer finds `N` and the state bound (`loop_bounds`).
- `float-error-bound`: algorithm `"lu"`, the solution of `A x = b` by LU factorization without
  pivoting and the two substitutions; every unknown within the bound of an exact solution,
  checked to solve `A x = b` (`VerifiedFloatErrorBound.lu`). The checker follows the program
  step by step with exact values and error bounds (`Float.slpRun_spec`), a method that also
  serves other factorizations.
- `float-error-bound`: algorithm `"ldlt"`, the solution of `A x = b`, `A` symmetric, by
  `L D Lᵀ` factorization and the three substitutions (`VerifiedFloatErrorBound.ldlt`), on the
  same method (`Float.progErrUp_spec`).
- `float-error-bound`: algorithm `"recurrence"`, the rounding error accumulated by a linear loop
  `x_{t+1} = A x_t + B u_t` (an integrator, a digital filter, a controller with its plant), for
  any inputs within a bound: at every step up to a number of steps, or at every step for ever
  when one step keeps a state bound and the claimed bound (`Float.recErrUp_spec`,
  `VerifiedFloatErrorBound.recurrence`). The Python producer finds such bounds
  (`recurrence_bounds`).
- The directed roundings of IEEE 754 (toward `+∞`, `−∞` and `0`) defined like rounding to nearest
  (`Float.Dir`, `Binary.roundDirRaw`), with their error model `|fl(x) − x| ≤ 2u|x| + 2η` proved
  (`Binary.roundDirRaw_err`, `Float.rounds_roundDirRaw`). `float-error-bound` takes a `rounding`
  field; the Python producer a `rounding` argument.
- Floating-point rounding proved: `Englib.Core.Float` defines the binary formats (`binary16`,
  `binary32`, `binary64`) and rounding to nearest, ties to even, as an exact function on
  fractions, with subnormal numbers and overflow, and proves that it gives the nearest number of
  the format, the error model `|fl(x) − x| ≤ u|x| + η` and no overflow below the largest finite
  number. The model the `relu-float-bounds` checker relies on is now a theorem
  (`Float.rounds_roundRaw`). Tested against Python's correctly rounded doubles.
- `float-error-bound`: algorithms `"lower"` and `"upper"`, forward and back substitution with
  a triangular matrix; the bound holds for every unknown (`Float.triScan_spec`,
  `VerifiedFloatErrorBound.lower`, `.upper`), in any order of each row's sum, products
  rounded or fused.
- Capacity design of plane frames with demands proved from equilibrium.
  `Civil.Frame.CapacityDesign`: a free body (multipliers of the equilibrium equations of some
  members and nodes, a virtual displacement) proves a protected part's demand equal to its
  expression in the hinge moments and load factors in every state in equilibrium with the loads
  (`Frame.evalT_eq_of_identityB`); with the capacity design check, every protected part holds
  whenever the fuses are within their overstrength (`Frame.capacity_holds`). New kind
  `frame-capacity-design`. Python: `frame_capacity_design` (the expressions and free bodies by an
  exact solve), `frame_capacity_certificate`; example `frame_capacity_design.py`.
- Plane frames: the principle of virtual work and the static theorem of plasticity
  (`Civil.Frame.Plastic`): a state in equilibrium within the linear interaction of axial force
  and bending rules out collapse of the rigid, perfectly plastic frame, for any convex section
  yield set through the same strengths. Every `frame` certificate now proves it
  (`VerifiedFrame.static`). New kind `frame-collapse` brackets the collapse factor of a load
  pattern with a static state and a mechanism; producer `frame_collapse_certificate` (linear
  program, made exact).
- Robust plane frames. `Frame.static_without`: the static theorem for a frame whose removed
  members carry no force. New kind `frame-removal` (alternate load paths): the frame stands
  without each listed member, one static state per scenario. `Civil.Frame.Ductile` (capacity
  design): with `2 γ bending ≤ shear L`, shear never reaches its strength before bending
  (`Frame.shear_le`); at a joint with columns `ρ` times stronger than the beams, the columns use
  at most `γ / ρ` of their strength while the beams yield (`Frame.joint_columns`). New kind
  `frame-ductile`. Python: `removal_scenario`, `frame_removal_certificate`,
  `frame_ductile_certificate`; example `frame_robust.py`.
- Cascading outages of a power grid. `Electrical.Power.Cascade`: stages of a cascade in the DC
  model, each a power flow with its lines out; the flows of a stage are unique
  (`DCGrid.State.ValidOut.flow_unique`), so the lines that trip do not depend on the solver;
  the check `DCGrid.cascadeBQ` is sound (`DCGrid.cascade_of_cascadeBQ`). New kind
  `grid-cascade`: after some lines are lost, the cascade stops within the limits, the slack's
  range and a bound on the load shed. Python: `grid_cascade` (the cascade followed exactly, islands
  balanced by shedding in proportion), `grid_cascade_certificate`; example `grid_cascade.py`.
- Numbers in certificates: wherever a certificate gives an exact fraction, it may now write a
  JSON number (`0.1`, `-2.5e3`: its exact decimal value, nothing rounded) or a string `"n/d"`
  as well as `{"num": n, "den": d}`, in every kind (`Englib.Cert.RatLit.fromJson?`, at most
  `maxDecimalPlaces` decimal places). The shared schema `rat` accepts the three forms.
- Producers write the short forms: Python (`fraction_text`, used by every producer;
  `read_fraction` reads any form; `compact` converts a certificate), and the one-file helpers
  for C++, Rust, Java, TypeScript and Fortran, which now also take floating-point numbers
  (written as a decimal that gives the same number back, read exactly). The example
  certificates, documentation pages and slides use the short forms (the example certificates
  are about a third smaller).
- Roadmap: arrays in a file beside the certificate, and proofs about floating-point rounding.
- The object form `{"num": n, "den": d}` is deprecated: it is still read, so that older
  certificates stay checkable, but the schemas mark it `deprecated` and nothing writes it.
- New kind `relu-float-bounds`: bounds on the outputs of a ReLU network run in floating point
  (`binary16`, `binary32` or `binary64`, rounding to nearest), with its sums in any order and
  grouping, with or without fused multiply-add, and no overflow
  (`Englib.Core.NeuralNet.Rounded`; `TSum.err` bounds the error of a floating-point sum in any
  order). Python: `relu_float_bounds`, `relu_float_bounds_certificate`; example
  `surrogate_float.py`.
- Less memory when checking large certificates: the JSON parser shares each field name, small
  integer and value equal to the one at the same place in the element before, instead of
  keeping copies (30–50% lower peak memory on certificates with long arrays of objects), and
  the checker no longer keeps the text of a certificate while checking it. Verdicts and
  messages are unchanged.
- Sparse models from data (`Core.SparseModel`): new kind `sparse-model`. A model made of a few
  monomials of the measured variables fits every data point within a tolerance (checked
  exactly, the terms computed by the checker from the data); excluded sets of terms carry
  Farkas weights proving that no model using only their terms fits, which proves the model
  irreducible (no term can be dropped) or the sparsest of its library. Python: `monomials`,
  `stlsq` (the thresholded least squares of SINDy), `exclusion`, `sparse_model_certificate`;
  example `sparse_model.py`.
- Variety reduction (`Core.VarietyReduction`): few part types for many uses (bolts, profiles,
  bar sizes). New kind `variety-reduction`: every use is served by a kept type that meets its
  rules (`atLeast`, `atMost`, `equal`), at most `maxTypes` types are kept, and no choice of as
  many types costs less than a bound proved by weak duality. Python: `reduce_variety`
  (sequentially thresholded relaxation, as in SINDy, or a mixed-integer program),
  `variety_bound`, `variety_reduction_certificate`; example `variety_reduction.py`.
  `Frame.StrengthOK.mono`: stronger members pass a frame strength check too.
- `variety-reduction`: optional tolerances on extra cost (`lightest`, `perUseTolerance`,
  `totalTolerance`): each use at most a share of the lightest design's parts cost above its own
  cheapest type, all uses together at most another share; checked on the chosen assignment
  (`VerifiedVarietyReduction.within_tolerance`, `light_le`, `Problem.partsCost_light_le`).
  Python: `tolerance=(per_use, total)` in `reduce_variety` and the certificate, defaults
  `PER_USE_TOLERANCE` (1 %) and `TOTAL_TOLERANCE` (3 %), `tolerance=None` for none;
  `lightest_types`. The bolt example now keeps 62 kinds within 1 % and 3 %.

## [0.9.3] - 2026-12-20

- New kind `assurance-case`: an argument in the Goal Structuring Notation (GSN Community
  Standard, Version 3) has only the links the standard permits, no circular support, and every
  line of it ends at evidence that passes; the Englib certificates it points to are checked too.
- New kind `cfg-useful`: every production of a context-free grammar is used in some derivation
  of a string of tokens from the start symbol (no useless or unreachable rule). For each
  nonterminal the certificate gives a production that derives tokens (with ranks) and one that
  reaches it from the start (with depths), checked in linear time. Theorem
  `Englib.Grammar.Useful.all_useful`. Python producer `cfg_useful_certificate`; example
  `grammar_useless_rules.py`.
- New kinds `integer-ranges` and `integer-cases` (`Englib.Core.IntRange`). `integer-ranges`: an
  integer computation (add, sub, mul, neg, abs, min, max, division and remainder by a constant
  rounded toward zero, shifts, saturation) keeps every node within its declared type or range
  for every input within its range, by interval evaluation on the pieces of a tree of splits;
  state variables make it a loop whose ranges are an invariant, so no node overflows at any pass
  (theorems `Program.check_sound`, `Program.run_valid`). `integer-cases`: a table of cases over
  integer variables has exactly one case at every point of its domain (`Table.check_sound`).
  Python producers `integer_ranges_certificate`, `integer_cases_certificate`.
- New kind `mealy-equivalence`: two deterministic Mealy machines give the same outputs on every
  sequence of inputs (`equivalent`), or the right one does on every sequence the left one allows
  (`conforms`, for an implementation against its specification). The certificate is a relation
  between their states, closed under every input with equal outputs, checked in one step per
  pair and input (`Englib.Core.Mealy`; theorems `Mealy.Relation.equivalent` and
  `Mealy.Relation.conforms`). A refusal gives a shortest sequence of inputs that tells the
  machines apart. Python producer `mealy_equivalence_certificate`; example `mealy_crossing.py`.
- Slides "Machine learning in Englib" (`docs/slides/ml-validation.tex` and its text version):
  output bounds and properties of ReLU networks proved for every input of a box
  (`relu-bounds`, `relu-proof`), the range of the training inputs, validation against data and
  what a proof does not say. Built and published with the other decks.
- New kind `state-machine`: a state machine whose transitions have interval guards and affine
  assignments on integer variables (or enumerations) is deterministic, has no deadlock outside
  its final states, and reaches every state, for every value of the variables
  (`Englib.Core.StateMachine`; theorems `Machine.deterministic_sound`, `Machine.no_deadlock`,
  `Machine.all_reachable`). Evidence: nothing for determinism (guards compared within each
  state and event), a tree of splits per state for no deadlock, and runs replayed by the checker
  for reachability. Python producer `state_machine_certificate`; example `state_machine_tank.py`.
- New kind `unit-consistency` (`Englib.Core.UnitCheck`): every equation of a program has the
  same dimension on both sides, and every coefficient is exactly the conversion its units
  require (times the physical constant the term stands for), or within a stated relative error
  for a rounded literal (theorem `Term.physical`). Units from the SI Brochure, 9th edition,
  version 4.01 (Tables 2, 4, 7 and 8), with exact sizes `q · πᵉ`; certificates may declare
  further units and base units. Python producer `unit_consistency_certificate`, `unit_factor`.
- The Windows checker is about as small as on Linux: it is linked without the `deriving` handlers
  (a meta import, used only when compiling), which pulled in Lean's elaborator.

## [0.9.2] - 2026-12-20

- Context-free grammars (`Englib.Core.Grammar`): leftmost derivations, ambiguity, and a proof
  that a grammar with a checked LL(1) certificate is unambiguous. Kinds `cfg-ll1` (nullable
  symbols, FIRST, FOLLOW and the table, checked by closure in linear time; a refusal names the
  conflicting productions) and `cfg-ambiguous` (a string with two leftmost derivations). The
  Python module `grammar` reads Lark and ANTLR 4 grammars, lists LL(1) conflicts and useless
  symbols, and searches for ambiguities. Examples: alarm rules, and three grammars from the
  ANTLR grammars repository.
- Maven Central packages: `io.github.englib-community:englib-cert` (the Java helper that writes
  and checks certificates) and `englib-check` (the class `englib.check.EnglibCheck`, with one
  classifier jar per platform, `linux-x86_64`, `linux-aarch64` and `macos-arm64`, holding the
  program of the GitHub release; it is copied to a cache folder at first use and checked
  against its SHA-256). `packages/maven/build.py` builds them; `.github/workflows/maven.yml`
  tests them on every platform and uploads them when the GitHub release is published. The Java
  helper now finds `englib-check` on the class path by itself.
- Fix: `npm.yml` published `packs/<name>.tgz`, which npm reads as a GitHub repository
  (`user/repo`); it now publishes `./packs/<name>.tgz`, so the npm packages of 0.9.1 can be
  published.
- `relu-proof`: lemmas (a bound on a variable proved by Farkas multipliers, then used in the
  subtree, bounds learned during the search) and splits on any variable at any value (an input of the
  box, or a neuron's phases). The Python producer writes lemmas with `lemmas="root"` or `"all"`
  and solves its linear programs with HiGHS when SciPy is installed.
- New kind `relu-proof`: a linear property of the output of a ReLU network over a box of inputs,
  proved by case splits on neurons with Farkas multipliers at the leaves (the proofs that complete
  verifiers can produce). Complete where `relu-bounds` is only sound; the Python
  producer `relu_proof_certificate` searches for the tree. Theorem
  `Englib.NeuralNet.Farkas.sound`.
- `tri-error`: a proved lower bound on the energy of the error (optional `lower`, a test function
  `w`: the error is at least `r / √N`, from the weak form and the Cauchy–Schwarz inequality;
  `Core.FiniteElement.TriLower`), and a proved range for the effectivity index of an error
  estimate made from a recovered flux, such as the Zienkiewicz–Zhu estimate (optional
  `recovered`). Python producers `tri_lower` (quadratic and cubic bubbles) and `tri_recovered`
  (superconvergent patch recovery or averaging); example `tri_zz_effectivity.py` (the
  estimate's effectivity on an angle section in torsion is proved to lie in [0.80, 1.11]).
- The native checker for Windows (x86_64): `englib-check.exe` in a release archive, a wheel of
  `englib-check` on PyPI, the crate `englib-check-windows-x86_64`, the npm package
  `@englib/check-win32-x64` and the Maven classifier `windows-x86_64`. The package workflows can
  test the programs of a run of `checker.yml` before a release (input `checker_run`).

## [0.9.1] - 2026-12-19

- npm and crates.io packages: `@englib/cert` and `englib-cert` (the TypeScript and Rust helpers
  that write and check certificates), `@englib/check` and `englib-check` (the native checker,
  through one package or crate per platform holding the program of the GitHub release, checked
  against its SHA-256). `packages/stage.py` builds them from a release's archives;
  `.github/workflows/npm.yml` and `crates.yml` test them on every platform and publish them when
  the GitHub release is published. The TypeScript helper now finds `@englib/check` by itself.

## [0.9.0] - 2026-12-19

- Cardiac simulation verification and validation, four new kinds:
  - `cardiac-bath-convergence`: the bidomain test problems with a bath of the FDA cardiac
    electrophysiology test suite (2023, Section 3.3). Their exact solution is proved in
    `Biomedical.CardiacTestProblems` (voltage, extracellular potential in tissue and bath,
    interface continuity and current balance, flux and ground). The checker checks the order of
    convergence of `V` in the tissue and of the extracellular potential everywhere, grounded or
    up to a constant.
  - `activation-times`: activation times (first crossing of a threshold, 0 mV in Niederer et
    al. 2011), action potential durations `APD_x` and conduction velocities, recomputed from the
    voltage traces (new model `Biomedical.ActionPotential`).
  - `guccione-stress`: a unit test of the material routine of a cardiac mechanics code for the
    Guccione law of the benchmark of Land et al. (2015). The new model `Biomedical.Guccione`
    proves `∂W/∂E_ij = C e^Q B_ij E_ij`.
  - `risk-informed-credibility`: a credibility plan or assessment following the FDA guidance of
    2023 (after ASME V&V 40). It checks the model risk from influence and consequence (Figure 2,
    or the project's grid), a rationale for every level below the one commensurate with the
    risk, and that every assessed level reaches its goal.
- Python: `cardiac_bath_certificate`, `fda_bath_exact`, `activation_time`,
  `action_potential_duration`, `activation_times_certificate`, `guccione_stress`,
  `guccione_stress_certificate`, `LAND_2015_GUCCIONE`, `fda_2023_model_risk`,
  `risk_informed_credibility_certificate`; four examples with valid and invalid certificates.
- `tri-error` scales with the size of the mesh. The check that no two triangles overlap uses a
  uniform grid (`HyperTri.Mesh.sepFast`), and the check for hanging corners a sort and sweep
  (`hangFast`), instead of trying every pair. Both are proved to imply the all-pairs checks
  (`sepOk_of_sepFast`, `hangOk_of_hangFast`), so the claims do not change. The error bound adds
  each triangle's share rounded up to 64 significant bits (`Mesh.eta2Up`, proved at least the
  exact `eta2`), because the exact sum's denominator grew with every triangle. On a mesh of
  10,240 triangles the check takes 88 s instead of 130 s; the overlap check grows linearly
  (about 4.5 s) instead of with the square of the number of triangles.
- The finite element producers (`tri`, `plate`, `brick`) round floats to one common grid of
  decimals (`_grid`) instead of the nearest fraction of small denominator. Their exact balanced
  fluxes then keep short numbers (at most about 60 bits instead of up to 1,530), which makes the
  checks about twice as fast. The certificates of the examples are regenerated.
- The axiom audit (`scripts/CheckAxioms.lean`) runs in under half a minute instead of about 40
  (CI) or 70 (a slow machine). It now gives two independent answers that must agree: Lean's
  own `collectAxioms` for every declaration, reading the axiom lists Lean records in the build
  files (`loadExts := true`, which the old audit missed, so it walked Mathlib again for each of
  45,000 declarations), and one search over the terms. The search is not trusted: its result
  must pass a closure check, proved sufficient in the script (`closedB_hashSet`). On failure the
  audit names every declaration that uses a forbidden axiom.
- `Englib.Core.FixedPoint`: intervals whose ends are integers scaled by `2^p`, rounded outward,
  with a proof for each operation that the true value stays inside (`Fix.mem_add`,
  `Fix.mem_mul`, `Fix.mem_divNat`, …).
- `sin` and `cos` sum their Taylor series on these intervals instead of exact fractions, which
  grew to about 3,000 bits, and compute both from one series (`TrigBounds.sinCos`), once per
  interval (`Formula.sinI`, `Formula.cosI`, equal by definition to the former intervals). The
  theorems `TrigBounds.abs_sin_sub_le` and `abs_cos_sub_le` are unchanged; the bounds are as
  tight as before (about `10⁻¹⁹`) and their numbers stay short. One enclosure of `sin` takes a
  fifth of the time; the slowest `robust` refusal checks in 7 s instead of 24 s.
- `GDT_DATUM_RULES`, the default rule set of `feature-control`, now comes from ISO 1101:2017,
  Table 2 and 8.2, each symbol cited by clause (it came from a manufacturer's tutorial): symbol
  names as in ISO 1101 (`roundness`, `circular run-out`), at most three datums in one frame,
  position still requires a datum (patterns under ISO 5458 are refused). Not yet reviewed by an
  expert. The example adds a refused frame with four datums.
- CI replays every declaration of Englib and of everything it imports (Mathlib included)
  through Lean's kernel, from scratch (`leanchecker --fresh Englib`, a job of its own of about
  10 minutes): the build files are no longer simply trusted when they are imported. Without
  `--fresh`, `leanchecker` crashes on modules that import Mathlib's tactics (`Mathlib.Tactic.Ring`
  itself, with Lean 4.36), which is why the first attempt failed.
- One-file helpers to write and check certificates from C++ (`examples/cpp/englib.hpp`), Fortran
  (`englib.f90`), Java (`englib/Englib.java`), Rust (`src/englib.rs`, with a `json!` macro) and
  TypeScript (`englib.ts`): a certificate is nested JSON with exact fractions `q(n, d)` (floats
  are refused), and `check` runs the local checker or the container image and returns the
  verdict. Each comes with a `noise_dose` example (US 29 CFR 1910.95, the certificate of
  `noise_dose_certificate` in Python), run in CI by `examples/run_all.sh`.
- Light checker: 16 more checker modules run without Mathlib (heat loss, runoff, bonds,
  Landauer limit, recovery, queues, Erlang B, enzymes, dosing, availability, spares, chemical
  equilibrium, chemostat biomass, model references, bar error and radioactive decay);
  their theorems about verified certificates are in `Meaning`.
  - Many older models get a `Defs` copy of what their checks run, over `Rat` and `Nat`.
  - `scripts/lightify.py` skips `omit … in`, `include … in` and `set_option … in` lines when
    it looks for a definition, drops `omit … in` in `Defs` copies of generic code, and wraps
    lines that grow over 100 characters before it builds.
  - `scripts/wrap_lean.py` cuts a line that goes on a string only between words of the string.
- Light checker: 49 more checker modules run without Mathlib (among them FMEA, risk, budgets,
  calibration chains, tool rooms, spanner swings, testability, assembly, logic, netlists, circuit
  topology, flow balance, modal combination, polygon sections, validation and verification,
  dimension chains, sampling plans, quantities, hazard quotients, plumes, insulation, worker
  doses and several materials and geomatics kinds); their theorems about verified certificates
  are in `Meaning`.
  - `circuit-topology` computes the current of every cable in one backward pass over the nodes
    (`Topo.Net.flowArray`, proved equal to `flow`), instead of a recursion per node.
  - `VerifiedRisk.accident_le` states the accident chance with the causes as lists
    (`causes.map List.toFinset`).
  - The model `Englib.Core.Modes.Combination` checks in seconds: the bounds of `ρ` go through
    `rhoLoOf` and `rhoHiOf`, so the kernel no longer evaluates `Nat.sqrt` while comparing the
    core and Mathlib instances.
  - New `Defs` for `Englib.Manufacturing.Additive`, `Englib.Manufacturing.Machining` and
    `Englib.Nanotechnology.AtomicLayer`; more hand-written copies over `Rat` in other models,
    each with its theorem `xQ_eq`.
- Light checker: 29 more checker modules run without Mathlib (echo, composites, treatment trains,
  parcels, Breguet range, reactors, clock bias, radio links, cantilevers, mass sensors, Mercator
  scale, fatigue, footings, drift, k-effective, gas heating, flame temperature, cardiac
  electrophysiology, reinforced concrete interaction, plane and space frames, truss design,
  logic equivalence, arithmetic and properties, circuits and fault trees); their theorems about
  verified certificates are in `Meaning`.
  - New `Defs` for `Englib.Biomedical.Imaging`, `Englib.Materials.Composites`,
    `Englib.Chemical.WaterTreatment`, `Englib.Geomatic.Shoelace`, `Englib.Materials.Fatigue`,
    `Englib.Control.Drift`, `Englib.Resources.Nuclear.KEff`, `Englib.Civil.Truss.Equilibrium`,
    `Englib.Core.Reliability.FaultTree` and `Englib.Core.Reliability.SinglePoint`; copies over
    `Rat` in `Core.Gas`, `Core.Gas.Mixture`, the flame temperature, concrete interaction, frame,
    truss strength and circuit models, each with its theorem `xQ_eq` (or `xQ_iff`).
  - `Boundary.Admissible` and `TrussSolution` moved to the truss `Defs` (same names);
    `Admissible` needs only `[Zero R]`.
  - The LRAT checks of logic equivalence, k-induction, properties and adder claims
    (`equivOk`, `seqOk`, `propOk`, `arithOk2`) moved to the `Defs` of their models (same names).
  - `FaultTree.singlePoints` keeps the first of repeated events with core Lean's `eraseDups`
    (Mathlib's `dedup` kept the last); the list holds the same events.
- Light checker: every kind runs without Mathlib (405 of 405). The last 39 kinds, converted by
  hand: vibration (forced, decay, frequency), feedback linearization, controllability, dwell
  times, invariant ellipsoids, fixed points, servos, H-infinity and H2, sector and Popov
  criteria, sums of squares (continuous and discrete), response times, linear systems, potential
  networks and linear programs, structural stability and buckling, frequency bands, modal
  frequencies and buckling modes, load combinations, plastic collapse, steam (`water`, boilers,
  turbines, wet turbines), Rankine cycles, plate, brick and triangle error bounds, truss
  stability, pipe networks and validated subcriticality. Their theorems about verified
  certificates are in `Meaning`.
  - `MatQ.Enum` gains `pos` (an element's place in the list) and instances for pairs `α × β`;
    `MatQ.memo` works over any such index types; new `MatQ.card_filter_eq_countP`.
  - `SwitchedLyapunovCertQ` and `LyapunovCertQ.decayMatrix` take any index type of modes.
  - New `Defs` for `Englib.Control.Sector.Continuous`, `Englib.Control.Sector.Popov`,
    `Englib.Control.ResponseTime`, `Englib.Core.Linear.VerifiedSolve`, `Englib.Core.Linear.Program`,
    `Englib.Core.Structure.Stability` (`LDLCertQ`), `Englib.Core.Structure.Envelope`,
    `Englib.Core.Structure.LimitAnalysis`, `Englib.Civil.Truss.Assembly` and
    `Englib.Civil.Hydraulic.PipeNetwork`; the sums-of-squares certificates over `Rat` and
    `gramQ`; `Turbine.SecondLawQ` and `WetTurbine.CheckQ` for steam; `eta2Q` and `goalValQ` for
    plates and bricks; the checks of triangle meshes (`HyperTri.Mesh.ok`, `okPar`, `eta2Par`,
    `goalPoly`, `restPoly`) moved to their `Defs` (same names), with a new `goalEstQ`.
  - `Par.sum` moved to `Englib.Core.Parallel.Defs` and needs only `Add` and `Zero`.
  - `HeadLossLaw.quadraticV1`, `hazenWilliamsV1` and `known` moved to the law's `Defs` (same
    names).
  - The verified certificates of truss stability, pipe networks, nuclear validation, triangle
    errors, steam and Rankine cycles keep the checked conditions over `Rat`; `Meaning` builds the
    model's objects from them (`VerifiedPipeNetwork.N`, `VerifiedValidation.app`, …) and states
    the same theorems as before. New `Boundary.loadCarrying_of_rigidBase_rows` (the support
    left inverse over some of the restrained directions).
- The checker no longer needs Lean's compiler or Mathlib to run, kind by kind. A program that uses
  any of Lean's own library starts all of it, which is most of the 110 MB of `englib-check`.
  - `Englib.Run.Json` is a copy of Lean's JSON (value, parser, printer, `FromJson` and
    `ToJson`) that imports only `Init` and `Std`. Every checker now reads certificates with it,
    and gives the same answer and message as before on all 1472 example certificates.
    `Englib.Run.Deriving` gives `deriving FromJson, ToJson` for it, at compile time only.
  - Models split what the checker runs (`Model/Defs.lean`, without Mathlib) from their theorems,
    and checkers move the theorems that need Mathlib to `Checker/Meaning.lean`. Where a model is
    stated over any field or with Mathlib's sums, `Defs` has the same definitions over `Rat`, and
    the model proves them equal. Done for 11 kinds of mechanical engineering: `noise-dose`,
    `betz-limit`, `fit`, `bearing`, `bolts`, `joint-group`, `spring`, `tools`, `vessel`,
    `static-equilibrium` and `shaft-strength`. `Core.Validity` needs no Mathlib any more.
  - `englib-check-light` (`CheckLight.lean`) runs these kinds with the same driver as
    `englib-check` (`Englib.Cert.Driver`, now shared): 4.1 MB stripped (1.1 MB compressed)
    instead of 111 MB, 25 MB of memory, 0.03 s for the 33 example certificates. CI builds it and
    checks that it has no Mathlib code and answers as the full checker
    (`scripts/check_light.py`). `Englib.Cert.Registry.Light` (generated) lists its kinds, and
    `scripts/light.py` says why a module is not light. When every kind is light, it replaces
    `englib-check`.
- `tools`: the number of different tools is now stated with `List.eraseDups` (Lean core) instead
  of Mathlib's `List.dedup`; it is the same number.
- `englib-check-fast` really imports no Mathlib now (its docstring said so; `Cert.Basic` did).
- `englib-check-fast` is 3.1 MB stripped (0.9 MB compressed) instead of 124 MB: `FastCheck.lean`
  is now a module, linked with `--gc-sections`. Both are needed: the main file of a program that
  is not a module starts all of Lean, so the linker keeps its compiler.
- `englib-check` is now the light program: one native program of a few MB (no Mathlib, no Lean
  compiler) for every kind, in the release archives, the `englib-check` wheels on PyPI and the
  container image. It replaces both `englib-check-light` and `englib-check-fast`, which are gone
  (`CheckLight.lean`, `FastCheck.lean`, `Englib.Cert.Registry.Light`); `sparse-system` runs as
  fast as with `englib-check-fast`. Building it compiles only the code the checker runs, so no
  Mathlib cache is needed (`lake build englib-check`, a few minutes).
- `requirements` and certificates without `kind` (`truss-equilibrium`) are now light too:
  `Englib.Practice.Requirements` imports no Mathlib (its proofs only needed core Lean).
- The GitHub Action builds only the native checker instead of all of Englib, and runs it.
- `CheckCert.lean` is a module (`public def main`, and a `meta import` of `Englib.Cert.Check`
  so that `scripts/englib-check` still runs it in the interpreter).
- `scripts/check_layers.py` requires `Englib.Cert.Registry` and `Englib.Cert.Check` to be light,
  so a checker that imports Mathlib fails CI; `scripts/check_light.py` checks `englib-check`
  against the interpreter on every example certificate.
- Light checker: formulas without Mathlib.
  - The formula layer runs without Mathlib: `Core.Formula`, its slopes, mean-value and pinning
    checks, the one- and two-input tables and curve tables, and case tables have `Defs` with
    copies over `Rat`, each proved equal to the model's (`encloseQ_eq`, `slopeQ_eq`,
    `checkPinnedQ_eq`, `partitionOkQ_eq`, …).
  - `robust`, `formula-cases`, `measurement-uncertainty`, the design-code checks,
    `equation-root`, the systems of equations (`Core.Equations.Krawczyk`), and the air quality
    and drinking water checks run without Mathlib. Their theorems about verified certificates
    are in `Meaning`.
  - New `Core.ListChain`: `isChainB`, a test that neighbours in a list are related, proved to be
    Mathlib's `List.IsChain` (`isChainB_iff`).
  - `scripts/lightify.py --resplit MOD…` splits a model again (after the models it imports got
    copies). It follows the copies of imported models, proves recursive copies by induction,
    uses copies written by hand (`xQ` with `xQ_eq`, marked "written by hand"), renames calls by
    dot notation and named instances, keeps in the model a structure whose statement would
    change, and treats any warning as a failure.
- Light checker: ODE trajectories in new coordinates and power grids without Mathlib.
  - `ode-trajectory` runs without Mathlib: `Core.ODE.Matrix`, `Core.ODE.Coord` and
    `Core.ODE.Path` have `Defs` with copies over `Rat`, and the decisions of their checks too
    (tables compared entry by entry).
  - The AC grid, AC power flow and DC power flow checks run without Mathlib: `Core.FlowNetwork`,
    `Electrical.Power.ACGrid`, `Electrical.Power.PowerFlow` and `Electrical.Power.DCPowerFlow`
    have `Defs`. Their theorems about verified certificates are in `Meaning`.
  - `DCGrid` and `DCGrid.State` need only `0` and `<` on their numbers. New one-pass checks
    `DCGrid.State.validB`, `validWithoutB` and `validForB`, `DCGrid.n1SecureB` and
    `DCGrid.genSecureB`, each proved to mean its property (`validB_iff`, …). A verified DC
    power flow certificate holds these checks; `VerifiedDCPowerFlow.n1Secure` and the other
    theorems still state the properties.
  - `scripts/lightify.py` splits models generic over a field with section variables
    (`variable (g : ACGrid n K)`), renames calls by dot notation on any value and on qualified
    names, keeps the names of structure fields, cuts `∑ j, if … then … else …` right, and
    no longer stacks empty sections.
- Light checker: matrices without Mathlib.
  - New `Core.MatQ`: matrices over `Rat` as functions (the same type as Mathlib's `Matrix`), with
    rows and columns indexed by `Fin n`, `Unit` and sums such as states then inputs. It has
    products, transposes, blocks and `LDLᵀ` certificates, each proved equal to Mathlib's
    (`MatQ.mul_eq`, `MatQ.psdCert_iff`, …). `MatQ.memo` stores a matrix whose entries are read
    many times.
  - `dlti-sector` and `dlti-contraction` run without Mathlib: `Control.Sector.Defs` has the
    system and certificate over `Rat` (`LureQ`, `SectorCertQ`), proved to be the model's
    (`SectorCertQ.valid_iff`). The theorems about verified certificates are in `Meaning`.
  - `dlti-lyapunov`, `ctlti-lyapunov` and `dlti-switched-lyapunov` too: the certificates of
    `Core.Dynamics.Lyapunov` (discrete, continuous, switched) have versions over `Rat` in their
    `Defs`, proved to be the model's (`LyapunovCertQ.valid_iff` and the like).
  - `dlti-lqr`, `dlti-bounded-real`, `dlti-small-gain`, `dlti-passivity`, `ctlti-passivity`
    and the three invariant-ellipsoid kinds (discrete, continuous, switched) too, on a shared
    system over `Rat` (`DLTIQ`, in `Core.Dynamics.StateSpace.Defs`).
- Fix: `cash-flow` results had the key `"npvQ"` and the verdict `npvQ` instead of `npv` since
  the light split. `scripts/lightify.py` no longer renames inside string literals.
- 245 kinds of 405 now check without Mathlib (`englib-check-light`: 8.4 MB stripped, 1.9 MB
  compressed, the same answers as `englib-check` on 598 example certificates). 50 `Core` modules
  are split like models; the bounds of `exp` have copies over `Rat` with a factorial of their own
  (`ExpBounds.fact`, `fact_eq`). `scripts/lightify.py` now also copies definitions over `ℚ` that
  use `∑`, `∏` or `|x|`, drops imports of models over `ℝ` that only theorems use, and restates
  fields stated with copies in `Meaning` proofs; `scripts/wrap_lean.py` wraps long lines.
- Light checker: 247 kinds of 405 now run without Mathlib.
  - `log` and the trigonometric bounds of `Core.Elementary` have versions over `Rat` without
    Mathlib, proved equal to the model's. The integer logarithms in base 2 are
    `natLog2` and `natClog2`.
  - New `Core.Elementary.Factorial` (`Englib.fact`, equal to `Nat.factorial`) and
    `Core.Elementary.Round` (`Englib.roundQ`, equal to `round`). `exp` uses `Englib.fact`.
  - `scripts/lightify.py` translates factorials and `round`. It also copies the definitions
    and instances that use a copied one, and splits the imported checkers first. A module that
    cannot be split is replaced in imports by the light modules below it.
- 171 kinds of 405 now check without Mathlib (`englib-check-light`: 6.9 MB stripped, 1.7 MB
  compressed, the same answers as `englib-check` on 415 example certificates).
  `scripts/lightify.py` splits a model into `Defs` (what its checker runs) and its theorems, and
  moves a checker's theorems that need Mathlib to `Meaning`; a definition stated over any field
  gets a copy over `Rat` with a proof that the two agree (`xQ_eq`).
- The native checker for every user: `.github/workflows/checker.yml` builds it for Linux
  (x86-64 and ARM, any distribution with glibc 2.17 or later) and macOS (Apple silicon), checks
  every example certificate with each build, attaches `englib-check-VERSION-PLATFORM.tar.xz`
  to the release and publishes the Python package `englib-check` (platform wheels holding the
  program). `pip install "englib-cert[check]"` installs it, and `englib_cert.check` (so also the
  one-line checks of `englib`) then uses it: no Lean, Mathlib or container needed, and a check
  starts in milliseconds instead of 2 s. The stripped program is a few MB (see
  `light-default.md`).
- `scripts/englib-check` runs the Lean of its checkout, whatever directory it is called from
  (before, elan picked the toolchain of the current directory, and the check failed when it
  differed).
- The macOS build runs on `macos-15`: GitHub no longer runs `macos-14` jobs.
- `Englib.Core.Parallel`: `Par.sum` and `Par.all` run a sum or a check in chunks on several
  cores (Lean tasks), proved equal to the plain ones (`Par.sum_eq`, `Par.sum_range`,
  `Par.all_eq`). `tri-error` uses them for the checks on every triangle and for the error bound
  (`Mesh.okPar`, `Mesh.eta2Par`), and no longer runs the checks on every triangle twice (the
  messages are worked out only when one fails): a mesh of 2,560 triangles checks in 7 s instead
  of 15 s on four cores.
- Faster refusals, with the same messages: `queue` finds the number of places that would be
  enough with a recurrence instead of a new sum of powers for each try (a busy line: 3.9 s to
  start-up time), and `robust` looks for a fix on every input at once (about 40 % faster on four
  cores).
- `trajectory` starts each step's search for the number of cuts from that of the step before,
  instead of from none (a stiff system: 50 s to 36 s; some bounds come out tighter).
- Slides for engineers who do not know Lean: `docs/slides/englib-slides.tex` (Beamer, the PDF
  for offline use) and `docs/slides/index.html` (the same slides as text: cards on a phone, one
  slide at a time on a wide screen, with arrow keys, buttons or swipes). Trust by design, Lean,
  Englib and its taxonomy, checkers and the Python library, examples from a rod to laws,
  controllers and validity ranges, and how to join. The website publishes both under `slides/`;
  `scripts/check_slides.py` checks that the two keep the same slide titles.
- README: `pip install englib-cert` and the checker's container image are available since
  0.8.0.
- Verification and validation of simulations, after Oberkampf and Roy (2010):
  `Core.Verification.Order` and kind `order-of-accuracy` (observed order, Eq. (5.22), bounds
  decided with fractions); `Core.Verification.GridConvergence` and kind `grid-convergence`
  (Roache's grid convergence index with the rule of Table 8.1, two or three meshes, proved
  against the real logarithm, power and square root); `Core.Validation.AreaMetric` and kind
  `area-metric` (Eq. (12.52), with probability boxes; the exact sum is proved equal to the
  integral); `Core.Credibility` and kind `pcmm` (predictive capability maturity model, Section
  15.2, colours of Table 15.4, aggregation triple of Eq. (15.1)).
- Neural networks: `Core.NeuralNet` and kind `relu-bounds` (interval bound propagation through a
  feed-forward ReLU network, optional splitting of the input box, refusal outside the range of
  the training inputs).
- Cardiac electrophysiology: `Biomedical.CardiacTestProblems` proves that the exact solutions of
  the FDA test problems (2023, after Pathmanathan and Gray 2014) satisfy the monodomain and
  bidomain equations, the cell model, the boundary and initial conditions, in any dimension;
  kind `cardiac-ep-convergence` checks a solver's convergence to them, computing the exact
  solution with proved bounds (`Core.Elementary.CosPi`: bounds of `cos (π c)`).
- Python producers in `englib_cert.verification`, `englib_cert.neural_net`,
  `englib_cert.cardiac`; examples `mesh_study.py`, `surrogate_bounds.py`,
  `cardiac_verification.py`; guide `docs/research-vv.md`.
- Validation against one experiment: `Core.Validation.Comparison` and kind
  `validation-comparison` (ASME V&V 20-2009 as quoted by Roache 2017: comparison error, validation
  uncertainty by root-sum-square or Roache's conservative Eq. (4), cases 1A and 2*, the model
  error bound `U_val + |E|`, decided with fractions against the real square root).
- Credibility: kind `nasa-credibility` (NASA-STD-7009B, 2024: five capability and six results
  factors, levels 0 to 4, project thresholds and gaps; `Credibility.nasaGap`).
- The published cardiac grid studies of Pathmanathan and Gray (2014, Tables II and III) as
  example certificates (`cardiac_published_studies.py`) and tests; the end time `T = 1` of the
  FDA problems is cited from that paper.
- `paired-comparison`: validation of simulated against measured values at the same sites (an
  activation or APD map, for example) by the RMS error and Pearson's correlation, as in
  Pathmanathan and Gray (2018); both decided exactly with the square roots squared out
  (`Englib.Core.Validation.Paired`). Python `paired_comparison`,
  `paired_comparison_certificate`; example `cardiac_map_validation.py` (synthetic measurements;
  a model with its fibres turned is refused).
- `guccione-uniaxial` (new kind): the uniaxial fibre test of a cardiac mechanics code. An
  incompressible block of Guccione material is stretched along its fibres, its lateral faces
  free. `Biomedical.Guccione` proves the closed-form nominal stress
  `λ C e^Q (b_f E₁₁ − b_t E₂₂/λ³) + λ T_a` (`nominal_eq`), and the checker compares the code's
  stresses with it. The example shows the error of a quasi-incompressible penalty that is too
  soft.
- `guccione-stress`: optional `activeTension`, the active stress `T_a f fᵀ` of Land et al.
  (2015, Eq. (2.13)).
- Python: `guccione_uniaxial_stress`, `guccione_uniaxial_certificate`; `guccione_stress` and
  `guccione_stress_certificate` take an active tension.
- Slides "Englib for research simulation" (`docs/slides/research-vv.tex` and its text version):
  four new frames on cardiac V&V. They cover the bidomain with bath, the Guccione law
  (material routine and uniaxial test), quantities of interest read off traces, and the FDA
  2023 risk-informed credibility framework. Every output shown is the checker's.
- `cohort-convergence` (new kind): a mesh study repeated over a cohort, after Galappaththige et
  al. (2022). Every case's error against its finest mesh, absolute or by the scaled infinity
  norm of a signal, must be within the bound on the chosen mesh, with an optional bound on the
  coefficient of variation (decided exactly, `Englib.Core.Verification.Cohort`). The report
  shows when a single-case study would have accepted a mesh the cohort does not. Python
  `cohort_convergence_certificate`, `cohort_errors`; example `cardiac_cohort_mesh_study.py`.
- `niederer-benchmark` (new kind): the N-version cardiac electrophysiology benchmark of Niederer
  et al. (2011). `Biomedical.NiedererBenchmark` states its set-up (Table 3) and proves the
  monodomain conductivities `527/3950` and `114/6475` S/m and the `√458 ≈ 21.4` mm line from P1
  to P8. The checker compares a code's set-up with Table 3, naming the classic slips
  (intracellular conductivities, χ or C_m per cm), and checks the grid convergence index of the
  activation time at P8 against the claimed uncertainty. Python
  `niederer_benchmark_certificate`, `NIEDERER_2011_SETUP`; example `niederer_benchmark.py`.

## [0.8.0] - 2026-12-14

- Checker: each checker module ends with its own certificate kinds, handlers and help lines
  (`Cert.KindEntry`, in `namespace Englib.Cert.Kinds.<Module>`); the generated
  `Englib/Cert/Registry.lean` joins them, and `Englib/Cert/Check.lean` went from 2,254 lines to
  about 230. A new kind touches only its own module, so separate teams no longer edit one shared
  file, and the chains of `else if kind == ...` that reached Lean's recursion limit are gone.
  The verdicts, messages and `--report` lines are unchanged on all 1,007 example certificates.
- `scripts/regen.py` rewrites every generated file (and resolves a merge conflict in one);
  `scripts/check_fast.sh [--lean]` runs the quick checks of CI in one command.
- Schemas: the definitions shared by several kinds (`rat`, `vector`, `matrix`, `exponents`,
  `poly`) are written once, in `schemas/common.schema.json`, and referred to from each kind's
  schema (they were copied into up to 171 files). `scripts/schemas.py --check` refuses a schema
  that defines its own copy. The accepted certificates do not change.
- Optimal control (`dlti-lqr`, `Control.LQR`): for `x[k+1] = A x + B u` and the cost
  `Σ xᵀQx + uᵀRu`, a gain `u = F x` **costs at most `x₀ᵀPx₀`**, **no input sequence costs less
  than `x₀ᵀPl x₀`** (counting its end state), so the gain is **within `1 + gap` of the best**;
  three matrix inequalities, each proved by an `LDLᵀ` factorisation. Python `lqr_certificate`,
  `lqr_gain`, `dare`, `lqr_cost_bounds`; new example `lqr_servo.py`.
- Position control (`servo-tracking`, `Control.Servo`): a servo that follows a planned motion of
  its model with feedforward and a correction `F (x − r)`; **the reference drops out of the
  error**, so an invariant ellipsoid of the error system proves that **the following error and
  the command correction stay within their limits at every step, for every planned motion**,
  under bounded loads and feedforward errors. Python `servo_certificate`, `following_bound`;
  new example `servo_tracking.py`.
- Small-gain theorem (`dlti-small-gain`, `Control.SmallGain`): two systems in a loop with
  proved energy gains and `γ₁γ₂ < 1` **cannot build up energy**: without outside inputs
  `(1 − γ₁²γ₂²) Σ |z₁|² ≤ V₁ + γ₁² V₂`, with outside inputs a finite energy gain over every
  horizon; for every pair of trajectories of the loop. Python `small_gain_certificate`; new
  example `small_gain.py`.
- Feedback linearization (`feedback-linearization`, `Control.FeedbackLinearization`): for a
  polynomial system `ẋ = f(x) + g(x) u`, a feedback `u = α(x) + β(x) v` and coordinates
  `z = T(x)`, the identity `ż = A z + B v` is checked as polynomials, so **along every motion
  the coordinates move exactly linearly**; with `v = K z` and a Lyapunov certificate of
  `A + B K`, **they decay exponentially**. `MvPoly.ev_congr`: a polynomial depends only on its
  variables. Python `feedback_linearization_certificate`; new example
  `feedback_linearization.py`.
- Sliding-mode control (`sliding-mode`, `Control.SlidingMode`): with the sliding condition
  `s ṡ ≤ −η |s|` outside a boundary layer `φ`, **`|s(t)| ≤ max(|s(a)| − η (t − a), φ)`**, and
  the tracking error is bounded by `|e(a)| e^{−λ(t−a)} + (S/λ)(1 − e^{−λ(t−a)})`, for every
  model error within the bound. `SlidingMode.le_of_fence`: a non-strict comparison principle.
  Python `sliding_mode_certificate`; new example `sliding_mode.py`.
- Adaptive control (`Control.Adaptive`, theorems): with the error equation
  `ė = −a e + b ⟨θ̂ − θ*, φ⟩` and the update law `θ̂̇ = −γ e φ`,
  **`V = e² + (b/γ)|θ̂ − θ*|²` never increases**, so the tracking error and the parameter
  errors stay bounded whatever the true parameters.
- Case tables of formulas (`formula-cases`, `Core.CaseTable`): a design rule written as cases on
  ranges of its inputs. Proved: **exactly one case applies at every real point of the domain**
  (an exact finite check on the ends and the midpoints between them); each formula has a range
  on its region (no division by zero there) and stays within limits; it strictly increases or
  decreases with an input; two cases meet with a jump of at most a tolerance (0: continuous).
  Messages name the point of a gap or an overlap. Python `formula_cases_certificate`, `case`,
  `when`; new example `formula_cases.py`.
- Modal combination (`modal-combination`, `Core.ModalCombination`): SRSS and CQC with Der
  Kiureghian's correlation; `0 ≤ ρ ≤ 1`, `ρ(1) = 1` and the symmetry in `β` and `1/β` proved;
  the checker brackets every `ρ` between exact rationals and **proves that each combined value
  lies between its claimed bounds**. Python `modal_combination_certificate`, `srss`, `cqc`; new
  example `modal_combination.py`.
- Fix: a derived JSON reader ignores the defaults of a structure's fields, so certificates that
  left out a field the schema marks optional were refused (`holes` of `polygon-section`, `name`
  of inputs, `parameters` of `equations`, `bands`, `moment` of wrenches, `den`, `rows`, `cols` of
  sparse systems, `properties`, `covers`, `steps`, `words`, `nets` of logic certificates).
  These readers now apply the defaults (`Cert.getOpt`).
- Reinforced concrete interaction points (`rc-interaction`, `Civil.Concrete.Interaction`): for a
  section of concrete layers and steel bars, a parabola-rectangle concrete law and elastic-plastic
  steel, each plane of strain gives an exact axial force and moment, **proved equal to the
  integrals of the stresses over the section** (fundamental theorem of calculus with one-sided
  derivatives at the kinks of the law, change of variables); strains checked within their limits.
  No code rule is applied. Python `rc_interaction_certificate`, `rc_section_forces`,
  `rc_ultimate_planes`; new example `rc_interaction.py`.
- Cross-sections bounded by polygons, with holes (`polygon-section`, `Core.PolygonSection`):
  exact area, centroid, second moments about the centroid and section moduli, as sums over the
  edges; proved: triangle moments add like signed areas, the sums do not depend on the fan
  point, parallel axis laws, centroidal moments are those of the centred section; checked
  exactly: rings simple, apart, holes inside. Python `polygon_section_certificate`,
  `section_properties`; new example `polygon_section.py`.
- Space frames (`space-frame`, `Civil.Frame.Space`): frames in three dimensions with rigid
  joints, six components of balance at every member and node, and the strength of every member
  everywhere along it in its own axes (axial force, two shears, torque, two bending moments,
  linear interaction), from exact checks at its ends; the axes need no square roots. Python
  `space_frame_certificate` computes the elastic state or takes another program's member end
  forces (`forces=`), and makes the balance exact by carrying rounding along a tree of members
  to a fixed support; new example `space_frame.py`.
- The checker's report (`englib-check --report`, `check(certs, report=True)`): each verdict
  also names the SHA-256 of the certificate file (`Cert.Sha256`, FIPS 180-4, compared with the
  standard's test messages), the Englib version and commit, the Lean version, and the Lean
  function and type (its proofs) that the verdict rests on, so a signed record can tie a
  verdict to one exact file and one exact checker.
- The checker as a container image (`Dockerfile`): the whole checker compiled to one native
  program (`lake build englib-check`), which needs no Lean, Mathlib or `.olean` file when it
  runs, on a minimal base image. `.github/workflows/image.yml` builds it, checks every example
  certificate with it, and publishes it for each release as
  `ghcr.io/englib-community/englib-check:<version>`. Python `check(certs, image=...)` (or
  `ENGLIB_IMAGE`) runs it, with only `docker` or `podman` installed.
- `englib-cert` on PyPI: `.github/workflows/pypi.yml` builds the package, tests the wheel in a
  fresh environment and publishes it for each release by trusted publishing.

- Sector nonlinearities (`dlti-sector`, `Control.Sector`): a loop `x[k+1] = A x + B φ`,
  `y = C x`, is exponentially stable for every nonlinearity whose channels stay in their
  sectors (saturation, dead zone, uncertain actuator gain), even one that changes with time:
  the discrete-time circle criterion, with an exact certificate (`P`, multipliers `τ`).
  Python `sector_certificate` searches `P` and `τ` by an LMI in pure Python; new example
  `sector.py`.
- The circle criterion in continuous time (`ctlti-sector`, `Control.Sector.Continuous`):
  `ẋ = A x + B φ(t)` with `V̇ ≤ −2αV` for every nonlinearity in the sectors;
  `sector_certificate(..., continuous=True)` searches the largest rate `α`.
- Regions of attraction (`sos-region`): a level `c` and a multiplier `s ≥ 0` with
  `−∇V·f − 2αV − s·(c − V)` a sum of squares prove that every motion that starts with
  `V < c` stays there and decays (comparison lemma). Polynomial maps in discrete time
  (`dt-sos-lyapunov`, `Core.Dynamics.Lyapunov.SOSDiscrete`): `ρV − V∘f − s·(c − V)` a sum of
  squares, globally (no multiplier) or in a region; `MvPoly.comp` substitutes polynomials
  exactly. Python `sos_region_certificate`, `dt_sos_lyapunov_certificate`; new example
  `sos_region.py` (a softening spring refused globally and certified near rest; a sampled
  system; a cascade).
- Polynomial Lyapunov functions by sums of squares (`sos-lyapunov`, `Core.MvPoly`,
  `Core.Dynamics.Lyapunov.SOS`): for `ẋ = f(x)` with `f` polynomial, a polynomial `V` with
  `V − ε|x|²` and `−∇V·f − 2αV` written as Gram forms, checked coefficient by coefficient,
  proves `x(t)ᵢ² ≤ e^{−2αt} V(x(0))/ε` for every motion. Python `sos_lyapunov_certificate`
  (pure Python, exact identities); new example `sos_lyapunov.py` (a hardening spring that no
  quadratic `V` covers).
- The Popov criterion (`ctlti-popov`, `Control.Sector.Popov`): `ẋ = A x + B f(C x)` is
  exponentially stable for every fixed, continuous nonlinearity in the sectors `[0, k]`,
  proved with the Lur'e–Postnikov function `xᵀPx + 2Σηᵢ∫₀^{yᵢ}fᵢ`. Python
  `popov_certificate`; the example proves a spring with a nonlinear extra stiffness that the
  circle criterion refuses.
- Bounded uncertain parameters (`Core.Dynamics.Lyapunov.Polytopic`): a switched Lyapunov
  certificate, or a switched invariant ellipsoid, for the corner models covers every model in
  their convex hull, even with parameters changing at every step
  (`VerifiedSwitched.robust_sq_le_inv`, `VerifiedSwitchedEllipsoid.robust_limit_le`).
  `parameter_corners` builds the corner models and checks exactly that the model is affine in
  the parameters (else it says to reparametrise, for instance by `1/m`). The cart example adds
  a mass known only to lie between 0.5 and 4 kg.
- Safe operating regions that contain a whole box of starting states: optional `starts` in
  `dlti-invariant-ellipsoid` and `dlti-switched-invariant-ellipsoid`, each checked exactly;
  Lean proves the limits from every state in their convex hull (`Core.QuadForm.Convex`:
  sublevel sets of a positive semidefinite form are convex). When the default ellipsoid misses
  a start, the producers search for another shape with an LMI solved in pure Python (the
  ellipsoid method, shared with `common_lyapunov_search`). The cart example certifies the box
  `|x| ≤ 1 m`, `|v| ≤ 0.5 m/s`, which the default ellipsoid misses. `starts` also work in
  continuous time (`ctlti-invariant-ellipsoid`, proved over `ℝ`), and
  `largest_operating_box` grows a box to the largest the search certifies.
- `englib.lyapunov(modes, P)`: stability of one system, or of a switched system whatever the
  mode at each step, from a Lyapunov matrix found by any LMI solver. `P` is rounded to
  fractions and the rate chosen exactly for it; claiming the solver's own optimal rate is
  refused, with the reason. A new notebook section and `docs/daily-usage.md` section show
  both. The checker's message for a negative pivot of `ρP − AᵀPA` now says that `ρ` is too
  small for this `P`.
- Common Lyapunov matrices without an LMI solver: `common_lyapunov_search` (pure Python)
  finds a `P` common to every mode by the ellipsoid method with a bisection on the decay rate,
  when the exact constructions fail. `switched_lyapunov_certificate` and
  `switched_invariant_ellipsoid_certificate` use it as a last resort; the result is rounded to
  fractions and checked exactly. The digital-controller example no longer needs `scipy`, and
  its jitter certificate improves from `ρ ≈ 0.862` to `ρ ≈ 0.852`.
- Dwell time with disturbances (`dlti-dwell-time-disturbance`): when switches are at least `τ`
  steps apart and `|w|² ≤ μ` at every step, `x[k+1] = A_{s(k)} x + B_{s(k)} w` stays bounded,
  `V(x[k]) ≤ jump · level`, with a bound on every state
  (`Control.InvariantEllipsoid.DwellTime`). Exact Python producer
  (`disturbed_dwell_certificate`); the dwell-time example adds a disturbance.
- Invariant ellipsoids for switched closed loops (`dlti-switched-invariant-ellipsoid`): one
  ellipsoid that `x[k+1] = A_{s(k)} x + B_{s(k)} w` never leaves, whatever the mode at each step
  and every bounded disturbance, with every limit holding in it
  (`Control.InvariantEllipsoid.Switched`). Exact Python producer
  (`switched_invariant_ellipsoid_certificate`); the example adds a cart that picks up and drops
  a payload at any step.
- Dwell time: switching between modes slowly enough (`dlti-dwell-time`). One Lyapunov matrix per
  mode, a bounded cost per switch, and a dwell time `τ` with `jump · λ^τ < 1` prove
  `V(x[k]) ≤ jump · θ^{⌊k/τ⌋} V(x[0])` for every switching sequence whose switches are at least
  `τ` steps apart, also with an average dwell time (`Core.Dynamics.Lyapunov.DwellTime`). The
  checker names the mode or switch that fails, or the shortest dwell time that would work. Exact
  Python producer (`dwell_time_certificate`) and an example (`examples/python/dwell_time.py`:
  two stable modes that blow up when alternated at every step, certified with 6 steps between
  switches).
- Invariant ellipsoids: a safe operating region of a closed loop (`dlti-invariant-ellipsoid`,
  `ctlti-invariant-ellipsoid`). An ellipsoid of starting states that bounded disturbances
  cannot push the state out of, with named limits on commands (actuator saturation) and states
  that hold everywhere in it; proved for every step, or every `t ≥ 0`
  (`Control.InvariantEllipsoid`, `Control.InvariantEllipsoid.Continuous`). The checker names
  the limit the ellipsoid crosses and how far it reaches. Exact Python producer
  (`invariant_ellipsoid_certificate`, `ellipsoid_contains`) and an example
  (`examples/python/invariant_ellipsoid.py`: a sampled cart with a force and a speed limit, a
  positioner with a voltage and an angle limit).
- Producers in every example language for `ctlti-lyapunov`, `dlti-bounded-real` and
  `ctlti-bounded-real`: C++, Fortran, Java, Rust and TypeScript now also certify the
  continuous stability and the `H∞` energy gain (sampled and continuous) of a damped
  oscillator, and check a tampered `γ²`. One algorithm in all five (floating-point doubling
  Riccati solve, `P` and `γ²` rounded on `1/10⁴` grids, exact `LDLᵀ`), byte-identical output;
  fused multiply-add is turned off in the C++ and Fortran builds for that.
- TypeScript producer example (`examples/typescript/warren_truss.ts`): the same truss
  equilibrium, truss stability (right inverse and assembly sequence) and `dlti-lyapunov`
  certificates as the C++, Java and Rust examples, byte-identical, on exact `BigInt`
  rationals. No packages and no compiler: Node 22.18 or later runs the file directly. Run by
  `examples/run_all.sh` and in CI.
- Passivity certificates: a system that cannot create energy. `Control.Passivity` and
  `Control.Passivity.Continuous` (the positive-real lemma): a certificate (`P ≽ 0` and the
  passivity matrix `≽ 0`) proves the dissipation inequality for the supply rate
  `2 w · z − ν |w|² − ρ |z|²` and, from rest, `ν Σ |w|² + ρ Σ |z|² ≤ 2 Σ w · z` for every
  input and horizon (`PassivityCert.Valid.passive`; over `ℝ`, `CTPassivityCert.Valid.passive`
  for every continuous input), so `0 ≤ Σ w · z` when `ν, ρ ≥ 0`. New certificate kinds
  `dlti-passivity` and `ctlti-passivity` (schemas, checker naming the input or state where the
  energy balance fails, Python producers `passivity_certificate` and
  `ct_passivity_certificate`), example `examples/python/passivity.py` (a mechanism whose
  physical energy is recovered as the storage, a two-mass chain with collocated and
  non-collocated sensors, a digital virtual damper). The floating-point Riccati solver of the
  `H∞` producers now takes any quadratic supply (`_supply_riccati`); the `H∞` certificates are
  unchanged.
- `H₂` certificates: how strongly a system responds to random disturbances. `Control.HTwo`
  and `Control.HTwo.Continuous`: a certificate (`P ≽ 0`, the Lyapunov-type matrix
  `≽ 0`, `trace(BᵀPB + DᵀD) ≤ ν`) bounds the output energy of every free motion by `V(x₀)`
  and the total energy of the impulse responses by `ν`, for every horizon
  (`H2Cert.Valid.impulse_energy_le`, `CTH2Cert.Valid.impulse_energy_le` over `ℝ`). New
  certificate kinds `dlti-h2` and `ctlti-h2` (schemas, checker, exact Python producers
  `h2_certificate` and `ct_h2_certificate`), example `examples/python/h2.py`.
  `StateSpace.castRat` (a rational system cast to `ℝ`) moves to `Core.Dynamics.StateSpace`.
- `H∞` energy gain in continuous time. `Control.HInfinity.Continuous`: the continuous
  bounded-real matrix (`StateSpace.ctBrMatrix`), its energy balance, the dissipation inequality
  `V̇ + |z|² ≤ γ² |w|²` and, from rest, `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²` for every continuous
  disturbance (`CTBoundedRealCert.Valid.gain_le`). New certificate kind `ctlti-bounded-real`
  (schema, checker, Python `ct_bounded_real_certificate` through the Cayley transform,
  `ct_hinf_norm_estimate`); `hinf.py` certifies the oscillators before sampling too.
- Performance certificates: how much a system amplifies a disturbance (`H∞`, energy gain).
  `Control.HInfinity`: the bounded-real matrix (`StateSpace.brMatrix`) and its energy balance
  (`quadForm_brMatrix`); a certificate (`BoundedRealCert`: `P ≽ 0` and the bounded-real
  matrix `≽ 0`) gives the dissipation inequality and, from rest,
  `Σ |z|² ≤ γ² Σ |w|²` for every disturbance and every horizon (`Valid.gain_le`). New
  certificate kind `dlti-bounded-real` (schema, checker, Python `bounded_real_certificate`
  with a floating-point Riccati solver whose result is rounded and checked exactly,
  `hinf_norm_estimate`), example `examples/python/hinf.py`.
- Stability when the delay changes at every step (jitter), and switched systems in general.
  `Core.Dynamics.Lyapunov.Switched`: one Lyapunov certificate common to every mode of
  `x[k+1] = A_{s(k)} x[k]` (`StateSpace.SwitchedLyapunovCert`) gives exponential decay,
  per-state bounds and convergence for **every** switching sequence. `Control.Delay`:
  `jitterLoop A B K D`, one matrix per delay from `1` to `D` samples (`jitter_step`), so a
  common certificate bounds the loop whatever the delay at each step (`jitter_sq_le`,
  `jitter_sq_le_inv`). New certificate kind `dlti-switched-lyapunov` (schema, checker,
  Python `switched_lyapunov_certificate`, `jitter_loop`, `dlyap_switched_exact`).
  `examples/python/digital_controller.py` certifies a gentle gain with a delay of 1 or 2
  samples: its common `P` comes from a floating-point LMI solve (`scipy`), rounded to
  fractions and checked exactly.
- Delays longer than one sample: `StateSpace.inputDelayLoop A B K d` in `Control.Delay`. When
  the command computed from `x[k]` reaches the plant `d` samples later,
  `x[k+1] = A x[k] + B K x[k−d]`, keeping the last `d` commands as extra states makes the loop
  linear again (`n + d m` states). Each step of the delayed loop is one multiplication by this
  matrix (`inputDelay_step`, `inputDelay_eq_pow`), so a `dlti-lyapunov` certificate for it
  bounds every plant state (`LyapunovCert.Valid.inputDelay_sq_le`, `inputDelay_sq_le_inv`).
  Python: `input_delay_loop`. `examples/python/digital_controller.py` shows that the moderate
  gain, stable with a one-sample delay, is unstable with two, and certifies a gentler gain.
- A tighter bound for each state of a stable linear system. Before, every state shared one
  bound, `xᵢ² ≤ V(x)/ε`. Now each state gets its own, `xᵢ² ≤ (P⁻¹)ᵢᵢ V(x)`
  (`sq_le_inv_mul_quadForm` in `Core.QuadForm`): the best bound the value of `V` alone can
  give. It holds for the transient (`LyapunovCert.Valid.sq_le_inv`,
  `CTLyapunovCert.Valid.sq_le_inv`) and for the ultimate bound under bounded disturbances
  (`Valid.disturbed_sq_le_inv`). `englib-check` computes `P⁻¹` itself and checks it exactly,
  so existing `dlti-lyapunov` and `ctlti-lyapunov` certificates get the new bounds with no
  change. It reports them as `stateBoundFactors` and, with a disturbance, `ultimateBounds`
  (Python: `ultimate_bounds`, `CheckResult.ultimate_bounds`). In
  `examples/python/digital_controller.py` the position's guaranteed bound drops from 0.148 to
  0.025.
- The motion of `ẋ = A x` exists and is unique: `Core.Dynamics.MatrixExp`. From the starting
  state `x₀`, the motion is `x(t) = exp(t A) x₀` (`ContLTI.freeResponse`). It solves the
  equation at every time (`hasDerivAt_freeResponse`), and every solution is one of these
  (`eq_freeResponse`). So the continuous-time Lyapunov theorems, which hold for any solution,
  now say that the system returns to rest from **every** starting state
  (`CTLyapunovCert.Valid.freeResponse_tendsto_zero`).
- Output feedback around a plant whose output also reads its input directly (`D ≠ 0`):
  `StateSpace.outputFeedbackWith G K M` in `Control.Feedback`. The output then appears on both
  sides of the loop equation `y = C x + D (K y + v)`. Given `M`, the inverse of `1 - D K`, the
  closed loop gives its only solution (`outputFeedbackWith_output`, `outputFeedbackWith_unique`)
  and steps the plant with it (`outputFeedbackWith_step`). `M` is data, so a certificate can
  supply it and the check `(1 - D K) M = 1` is exact. With `D = 0` it is `outputFeedback`.
- A plant and a controller in a feedback loop: `StateSpace.feedback G₁ G₂ N` in
  `Control.Feedback`. The controller reads the plant's output, and the plant's input is the
  controller's output plus an outside input. Both may read their input directly. Given `N`,
  the inverse of `1 - D₂ D₁`, the loop input `feedbackInput` is the loop equation's only
  solution (`feedback_loop`, `feedback_unique`), and the combined system steps both systems with
  it and outputs the plant's output (`feedback_step`, `feedback_output`).
- Every Englib file is now a module of Lean's module system, like Mathlib's: `module`, then
  `public import`, then `@[expose] public section` after the file's description. Other files
  still see the bodies of definitions, so `decide` and the certificate checkers work as before.
  Tests, `CheckCert.lean` and the scripts stay ordinary files. `scripts/to_modules.py` converts
  a file; `scripts/mk_all.py` writes `Englib.lean` as a module.
- Documentation for everyday use. The README starts with a beam check and is about a quarter of
  its old length. Each field's modules are on their own page (`docs/fields/`), the certificate
  kinds on `docs/certificate-kinds.md`. The daily-usage guide is organised by problem: beams
  (strength and deflection), columns, pipes, frames, tanks, dispatch. Its example adds beam
  deflection, column buckling and pipe head loss. The website now shows these pages.
- Examples by problem (`docs/examples-by-problem.md`): all 241 Python examples, grouped by topic
  (beams, pipes, machines, circuits, ships, ...), each shown as the question it answers. It is
  written by `scripts/examples_index.py`, which also lists any example left out. The tutorial
  and the examples page now send readers who only want to check a calculation to these guides.
- Controllability and observability (`Core.Dynamics.Controllability`, kind `controllability`).
  For `x(k+1) = A x(k) + B u(k)`, `y(k) = C x(k)`: a pass proves the inputs reach any state in
  `n` steps, or that the first `n` sensor readings give the starting state. A refusal names the
  combination of states the inputs can never change, or the change the sensors can never see,
  for all time (Cayley–Hamilton). Full rank is checked modulo the prime `2³¹ − 1`, which proves
  it over the fractions (the determinant is not 0). Random dense systems with one input and
  one sensor: 80 states in 12 s (415 s with exact fractions), 160 states in 76 s.
- Head-loss laws by name and version (`Civil.Hydraulic.HeadLossLaw`): `pipe-network` takes an
  optional `law`, `quadratic` 1 (the default, as before) or `hazen-williams` 1 (flow exponent
  1.852, from the US EPA Draft EPANET 2.2 Users Manual, Table 3.1). The checker proves two
  fractions lie on each side of `|Q|^0.852` and checks the head drop against both. The balance
  theorems now hold for any law.
- Network balances are computed in one pass over the edges, with a proof
  (`FinGraph.outflowArr_eq`). Pipe networks, DC power flow (and its N−1 checks), circuits and
  flow balances used to add up every edge for every node: 40,000 pipes now take 8 s, 40,000
  buses 9 s.
- End of life (`Practice.EndOfLife`, kind `end-of-life`): the share of a product's mass that is
  reused or recycled meets the target. A refusal names the fewest parts that would close the
  gap. `radioactive-decay` is also documented for pollutants that break down at a steady rate.
- `mix-ups`, `trade-off`, `end-of-life`, `testability` and `assembly` decide their checks with
  plain loops, so they stay fast on tens of thousands of parts. Before, 2,000 faults took 33 s
  to tell apart, and 5,000 parts took 38 s to plan; now both take seconds.
- `uncertainty-budget` and `calibration-chain` also stay fast on long lists: 20,000 sources
  took 110 s, now under 3 s; a chain of 5,000 steps took 34 s, now under 3 s. Reports that
  rank items (uncertainty sources, FMEA modes, obstacles) sort with merge sort, which stays fast
  when many values are equal.
- Crane lifts (`Civil.Construction.Lifts`, kind `lifts`): every lift is within its crane's
  load chart, read at the next larger listed radius. A refusal says how close the load must
  come, or which other crane can lift it.
- Machines (`Manufacturing.Capability`, kind `machines`): each part is within what its machine
  can do (length, thickness, bend radius, tolerance grade). A refusal names the value out of
  range and the listed machines that can make the part.
- Mix-ups (`Practice.MixUps`, kind `mix-ups`): no plug or part fits another's place within
  reach, and none can go in the wrong way round. A refusal names the two parts and the fix.
- Decay heat: `radioactive-decay` also checks that decay heat has fallen below the cooling
  capacity (documented, with an example). No decay-heat data is built in.
- Trade-offs (`Practice.TradeOff`, kind `trade-off`): no option beats the chosen one on every
  criterion. A refusal names the option that does, with the numbers side by side.
- Single points of failure in a network (`Practice.SinglePoints`, kind `single-points`): names
  every part whose failure alone cuts the target off from the source, and proves the list is
  exact. Fast on large networks. `"redundant": true` refuses any single point and suggests a
  link around it.
- Testability can now prove that every two faults are told apart (some test sees one and not
  the other), so a pattern of failed tests points to one fault. `"isolate": true` refuses a table
  where two faults are seen by the same tests, and names them.
- Calibration chains (`Practice.CalibrationChain`, kind `calibration-chain`): from a reference
  standard down to the instrument in use, each step's uncertainty so far is within its limit. A
  refusal names the step and what to change.
- Logic levels (`Electronics.LogicLevels`, kind `logic-levels`): each chip input reads the
  output driving it right, with a noise margin, and is never driven above its largest voltage.
  Usual TTL and CMOS thresholds included. A refusal says what goes wrong and the usual fix.
- Room for the tool (`Practice.ToolRoom`, kind `tool-room`): a socket or key fits over each
  bolt, with no obstacle in its way and enough height. Each bolt is compared only with the
  obstacles within reach, with a proof that the others are far enough. A refusal says what is in
  the way and by how much.
- Room to swing a spanner (`Practice.SpannerSwing`, kind `spanner-swing`): an open-end spanner
  can swing around each bolt, from its start to its finish direction, without touching any
  obstacle. Each obstacle is out of reach or kept apart by a straight line, checked with exact
  fractions. A refusal says what is in the way and by how much.
- Assembly order (`Practice.Assembly`, kind `assembly`): from which part is in the way of which,
  an order in which every part can go in, and, for maintenance, exactly the parts to take off to
  reach a given part. A loop that makes any order impossible is named.
- Toolkits (`Mechanical.Machine.Tools`, kind `tools`): every fastener of a design can be turned
  with a tool from the kit, with at most so many different tools. Ships the spanner and hex key
  sizes for M1–M64. A refusal names the missing tools, or the least used ones.
- Availability (`Practice.Availability`, kind `availability`): a chain of parts, some with spare
  copies, works at least a target share of the time. A refusal proposes more copies or a shorter
  repair time for the weakest part; a pass names copies you could drop.
- Spare parts (`Practice.Spares`, kind `spares`): the stocks of spare parts last a period with
  the chance asked for (random failures at a steady rate). A refusal gives the smallest stocks
  that pass; a pass names spares you could do without.
- Fits between holes and shafts (`Mechanical.Machine.Fits`, kind `fit`): a fit such as `H7/g6`
  gives the gap or overlap the design needs, for every pair of parts made within limits. A
  refusal proposes a common fit that passes; a pass names an easier one if any.
- Radioactive decay (`Resources.Nuclear.Decay`, kind `radioactive-decay`): after a wait, the
  substances left are below a limit. Counted on the safe side (whole half-lives). A refusal
  names the main substance and the shortest wait that passes.
- Uncertainty budgets (`Practice.UncertaintyBudget`, kind `uncertainty-budget`): the
  expanded uncertainty `k √(Σ (c u)²)` of a measurement is within its limit, checked exactly on
  squares. A refusal names the biggest sources and the target for the biggest one.
- Catalogs: metric threads M1 to M64 with coarse and fine pitches, bolt property classes 4.6
  to 12.9 (`Mechanical.Machine.Fasteners`), and IPE steel beams IPE 80 to IPE 600
  (`Civil.Steel.Profiles`). All from public secondary sources, marked as such.
- Catalog of common electronic parts (`Electronics.Components`: 1N4001–1N4007, 1N4148,
  BC548, 2N2222A, 2N2907, NE555) with their maximum ratings. A `derating` entry may name the
  part (`"part": "1N4004"`) instead of its rating; a refusal proposes a part of the same kind
  that passes, and a pass names a second source for each part.
- Beams by profile name: a `beam` may give `"profile": "IPE 240"` (or HEA, HEB) instead of
  its section. A refusal proposes the lightest profile of its series that passes; a pass names
  a lighter one that would also pass; both name a lighter profile of another series if any.
- Catalogs of HEA 100–1000 and HEB 100–1000 steel profiles (`Civil.Steel.Profiles`).
- Bolts (kind `bolts`): standard bolts named as sold (`"M12"`, class `"8.8"`) hold a pull.
  A refusal proposes real bolts that hold (a bigger size, a stronger class or more bolts); a
  pass points to a smaller size that would also hold; a size that does not exist is refused
  with its neighbours.
- Drift and ageing in `robust`: an input's `drift` (a fraction, either way) widens its range,
  so the proof covers the whole service life. The report names the inputs with drift.
- Testability (`Practice.Testability`, kind `testability`): faults and the tests that see
  them. Proved: every fault is seen by some test. The report also lists faults that no test
  tells apart (advice).
- Faults that spread (`Practice.FaultSpread`, kind `fault-spread`): parts, arrows of what
  affects what, barriers and hazards. Proved: no fault reaches a hazard. A refusal gives the
  path the fault takes. Checked in one pass over the arrows.
- Operating ranges (`Practice.OperatingRange`, kind `operating-range`): every part is rated
  for the conditions (temperature, humidity, …) of the place where it is used. A refusal names
  the part, the condition and the rating needed.
- Derating (`Practice.Derating`, kind `derating`): every part stays within a share of its
  rating set by the rule followed. Parts not recommended for new designs or no longer made
  give a warning, or a refusal in strict mode. A refusal gives the rating needed.
- FMEA (`Practice.FMEA`, kind `fmea`): a table of failure modes with severity, occurrence and
  detection ratings. Proved: every part has a mode, every serious mode has an action, and the
  risk after each action is below its level. The levels come from the file (the method or
  standard followed). A refusal lists every problem.
- Single points of failure (`Core.SinglePoint`): a `fault-tree` report names the basic events
  that cause the top event on their own. With `"singleFailure": true` the certificate claims
  there are none, and a refusal names them. Proved against the tree's meaning
  (`FaultTree.alone_iff`).
- Requirements traced to evidence (`Practice.Requirements`, kind `requirements`): each
  requirement is shown by evidence (an Englib certificate, checked in the same run, or a test,
  analysis, inspection or demonstration) or split into requirements that are. Proved: every
  requirement leads down to passing evidence. A refusal lists the requirements not shown yet
  and why.
- Budgets (`Practice.Budget`, kind `budget`): a quantity that adds up (mass, power, cost) over a
  tree of subsystems, with margins for what is not yet known. Proved: every total is within its
  allocation, the parts' shares fit within their parent's, and nothing is counted twice or
  missed. Checked in one pass. A refusal names each item over its allocation, how much to cut
  and its biggest part.
- Catalogs of standard parts (`Core.Catalog`), starting with the resistor values E6 to E96
  (`Electronics.ESeries`, IEC 60063:2015 as listed by a public secondary source, still to be
  checked against the standard). A `divider` certificate may name its series
  (`"series": "E24"`): a resistor outside it gives a warning, or a refusal with
  `"strict": true`, and a refusal proposes a pair of real parts, from a tighter series if
  needed ("R1 = 10 kΩ and R2 = 4.99 kΩ (E96, ±1%)").
- Advice for checks of one value against a limit (`beam`, `braking`, `cable`, `deadweight`,
  `footing`, `grade`, `pipe-loss`, `risk`, `scaffold`, `spring`, `sprayer`, `stall`,
  `thermal-shock`, `torsion-box`):
  - on a pass: the room left to the limit, how far each input can move before the limit is
    reached, and how much 1% more of each input changes the value;
  - on a fail: the smallest change of one input that meets the limit.
  Each number is computed again exactly at the value shown (`Cert.adviseOk`,
  `Cert.adviseFail`).
- Fixes on failure for `bill`, `dosing`, `fatigue`, `hazard`, `landauer`, `motion-profile`,
  `recycling`, `runoff`, `storeys` and `weight-balance` (for example "move 9.1 kg of load
  1 m forward", "recycle at least 40 more"); `storeys` also reports the room left on a pass.
- More refusals point at the problem and say what to change:
  - circuits: the node where the currents do not add up, or the branch where Ohm's law fails;
  - trusses and frames: the node or member that does not balance; for a frame member, which
    check fails (axial, shear, bending at which end), by how much, and how much stronger;
  - bolt groups: the most loaded piece and how much larger every piece must be;
  - waiting lines: how many places are needed; heat loss: the heating power needed;
  - beams: the moment of inertia needed;
  - validated models: the range the tests cover when a value is outside it.
- Values beyond a limit are written as decimals, with how far they are beyond it
  (`33.8% too high`). Tiny numbers are written with their power of ten (`1.5e-7`), never as 0.
- `robust` refusals no longer suggest a new limit (limits usually come from a standard), and
  look for fixes faster.
- Refusals now say what to change:
  - timing: the slowest path, gate by gate, and the shortest clock period that works; for hold,
    the delay to add;
  - `tolerance`: which part to tighten and to what, the share every tolerance would need, or
    the shift of the nominal sum that makes today's tolerances fit;
  - `dimension-chain`: the dimensions that set the failing distance, and a new tolerance of
    one of them that passes (only the side that falls short changes).
- `robust`: with `"margins": true`, the checker also proves how far the result stays from the
  limits and how far each input range can grow before a limit is reached, and ranks the inputs
  by how much they change the result (`RobustMargins`). Example: `robust_margins_beam.py`.
- `robust` refusals now say what to change: the worst point found that breaks a limit, the
  smallest change of one input range that passes the check.
- New kind: `logic-property` (`Electronics.Property`): signals of a circuit with flip-flops that
  are 1 at every clock step after reset (the assertions of a hardware design), proved by
  k-induction with checked SAT proofs, and covers (an input sequence after which a net is 1).
  A refusal gives the shortest input sequence found that breaks a property. Producer:
  `logic_property_certificate`. Example: the alarm counter of a pump controller that must stop
  at 9; a version that stops at 15 is refused at clock step 11.
- Logic refusals after reset now give the shortest input sequence found, with repeated steps
  put together (`steps 1 to 10: en = 1`).
- Logic checkers say exactly what is wrong when they refuse a certificate, in plain words:
  - `logic-arithmetic`: an input where the formula is false, the value of each side, and the
    wrong output bits; for a wrong rule, the input values where it fails; for a wrong adder
    claim, two numbers whose sum comes out wrong.
  - `logic-equivalence`: an input (or, after reset, a short input sequence) where the outputs
    differ, or the invariant clause that is false and when.
  - `logic-schematic` and `logic`: the inputs, by name, where the truth table is not met; the
    gate that reads a wire too early; plainer timing, fan-out and short-circuit messages.
  The examples are found by simulation, only to explain a refusal; they never make a
  certificate pass.
- `logic-arithmetic`: multipliers with a fast final adder (carry look-ahead, parallel prefix),
  as synthesis tools build them. A step can claim that a group of gates adds two words; the
  checker proves it with a SAT proof (LRAT) against a ripple-carry adder that it builds and
  checks itself, then uses the sum in one step (`Electronics.ArithAdder`, as in the AMulet
  tools). Yosys multipliers of 8, 16 and 32 bits are now proved in 4 to 10 s; before, 8 bits
  did not finish in 5 minutes. Producer: `steps="final-adder"` (`find_final_adder`,
  `final_adder_step`); constants are now replaced as soon as a step reads them. New:
  `Netlist.Circuit.exists_consistent` (every well formed netlist has values on its nets).
  Example: a 16 × 16 multiplier with a Kogge-Stone final adder, proved exactly.
- `logic-arithmetic`: a formula checked modulo `2^k` is reported as exact when the two sides
  always differ by less than `2^k`, worked out from the ranges of the words
  (`Netlist.Arith.exactOk`, `exact_of_dvd`; `VerifiedLogicArithmetic.holds_exactly`).

- `plate-error`: plates of any shape made of grid cells (an L shape, holes, notches: `cells`),
  and held or insulated per cell side (`insulatedX`, `insulatedY`), so an edge can be held on one
  part and insulated on another. The Python producer builds the balanced flux cell by cell (side
  flows by least squares, made exact along a spanning tree), so it works on any such shape.
- `plate-error` and its `goal`: the proof now allows the true solution's slope to grow without
  limit at cell corners, as long as it grows more slowly than `1/r`. This is what happens at
  the corners of a plate under a uniform load, at the inner corner of an L shape or a hole,
  where an edge changes from held to insulated, and at the tip of a cut. Before, the theorem
  said nothing in those cases. New: the divergence theorem on a box for fields that blow up at
  its corners (`Hypercircle2.integral_divergence_corners`).
  Example: the torsion constant `J` of a 100 x 100 x 10 mm steel angle, proved between 55,900
  and 62,067 mm⁴; the thin-wall estimate (63,333 mm⁴) is refused
  (`examples/python/plate_torsion_angle.py`).
  Example: the average neutron flux in fuel around a control-rod channel (a quarter model with
  a hole), proved in [17.475, 17.845] n/cm²/s; the value without the rod is refused
  (`examples/python/plate_rod_channel.py`).
- `Core.Poly3`: polynomials in three variables, with exact derivatives, values on planes and
  integrals over boxes. `Core.Div3`: the divergence theorem on a box in three dimensions, also
  for fields that blow up along the box's edges.
- `Core.Hypercircle3`: finite element error bounds for solids made of bricks (3D), proved in Lean.
  The solid can have any shape built from grid bricks (an L-shaped beam, a block with a channel)
  and several materials. Each face on the boundary is held or insulated. For every exact
  solution, the energy of the error is at most `η²` (`Brick.Sol.energy_le`). The slope of the
  true solution may grow without limit along the edges and at the corners of the bricks.
  New certificate kind `brick-error` (schema `schemas/brick-error.schema.json`), and the Python
  helpers `brick_fem` (trilinear finite elements) and `brick_error_certificate` (builds the
  balanced flux brick by brick). Example: the neutron flux in a fuel block with a reflector, on
  two meshes: proved within about 37 % (in energy) on the coarse mesh and 10 % on the refined
  one; a claim of 10 % for the coarse mesh is refused (`examples/python/brick_source_block.py`).
- A new track: checks on data exported from drawings and models. First kind:
  `dimension-chain` (`Manufacturing.DimensionChain`). Along one direction, it proves that every
  feature is placed exactly once from the datum (no missing and no redundant dimension), that
  reference dimensions add up, and that the worst-case tolerance stack-up meets each limit;
  the worst case can really happen. Python producers from data, CSV, or DXF drawings (optional
  `ezdxf`). Example: a stepped shaft and a floor plan, with four refused drawings
  (`examples/python/dimension_chain_shaft.py`).
- Second kind of the new track: `circuit-topology` (`Electrical.Power.CircuitTopology`). On a
  one-line diagram, it proves that every load is fed and behind a breaker or fuse, that there
  is no loop, and that every cable and device stays within its rating for any AC currents that
  obey Kirchhoff's law. Python producers `circuit_topology_certificate`, `cable_currents`,
  and `cables_from_topology`, which hands the same currents to the `cables` kind. Example: the
  supply of a small workshop, with six refused diagrams
  (`examples/python/circuit_topology_building.py`).
- Third kind of the new track: `flow-network-balance` (`Core.FlowBalance`), for P&ID and HVAC
  diagrams. It proves balance at every node (so sources give what sinks take), that each flow
  goes the drawn way within its line, and that every vessel has a relief path with no
  isolation valve, in the drawn direction of flow, and enough relief capacity. Producers `flow_network_certificate` and
  `flow_network_from_csv`. Example: a separator with two safety valves and an air-handling
  unit, with six refused diagrams (`examples/python/flow_network_plant.py`).
- Fourth kind: `logic-schematic` (`Electronics.Netlist`), for logic schematics. It proves one
  driver per net, no loop without a flip-flop (so the inputs and the state fix every net), the
  fan-out limit, and each row of a truth table or state table. Producers
  `logic_schematic_certificate`, `logic_truth_table` (the table from a Python function) and
  `logic_schematic_from_yosys` (Yosys JSON netlists). Example: a full adder and a 2-bit counter,
  with five refused schematics (`examples/python/logic_schematic_adder.py`).
  A table that lists every input and state is proved **complete**: the schematic then does
  exactly what it says. With gate delays from the data sheets, the checker also proves the
  **set-up** and **hold** times of every flip-flop for any delays within those values (static
  timing; clock skew not modelled).
- Fifth kind: `model-references` (`Building.ModelReferences`), for building models next to
  `clash`. It proves that references to storeys, hosts and supports hold, and that every
  structural element has a load path to a foundation. Producers
  `model_references_certificate` and `model_references_from_ifc` (optional `ifcopenshell`).
  With bounding boxes, it also proves that every support touches what it carries and every
  door or window touches its wall. Example: a two-storey frame, with six refused models
  (`examples/python/model_references_house.py`).
- SPICE: `spice_circuit_certificate` reads linear SPICE netlists (R, L, C, V and I, with
  LTspice `Rser=`) in DC or at one AC frequency, and writes a `circuit` certificate. The
  `circuit` checker now names the node or branch over its limit. Example:
  `examples/python/spice_filter.py`.
- Verilog and VHDL, through Yosys: `logic_schematic_from_yosys` now reads real Yosys output:
  - all of Yosys's simple gate cells, with new `mux`, `zero` and `one` gates;
  - flip-flops with a synchronous reset and an enable;
  - constant bits, and one clock.

  Example: a 4-bit counter written in Verilog, with all 256 rows of its state table proved
  (`examples/python/logic_schematic_counter4.py`).
- Seventh kind: `logic-equivalence` (`Electronics.Equivalence`): two netlists give the same
  outputs and next state for every input and state, even when a truth table would be far too
  long. The checker builds the formula itself (a miter) and checks a SAT solver's LRAT proof
  with Lean's own verified LRAT checker. Producer `logic_equivalence_certificate` (runs
  CaDiCaL, which comes with Lean; if the netlists differ, it gives an input where they do).
  Example: a 16-bit ripple-carry adder against a Kogge-Stone adder (33 inputs, 8.6 billion
  rows), with a wrong adder and a misused proof refused
  (`examples/python/logic_equivalence_adders.py`).
  AND, NAND, OR and NOR gates give `k + 1` clauses, not `2^k`. XOR and XNOR gates with 3
  inputs or more become chains through helper variables (about `4 k` clauses; Lean proves the
  helpers can always be filled in). Example: a 64-bit parity check, one wide XOR gate against a
  tree. Faster checking: Lean's compiled LRAT parser, and the gates sorted in one pass. A pair
  of 512-bit adders checks in about 20 s, from 86 s.
  Inputs are matched by name; outputs and flip-flops too, when both netlists use the same
  names.
  **After reset** (`Electronics.SeqEquivalence`): with `depth` and `stepProof`, two netlists
  whose flip-flops do not match (a binary and a Gray-code counter; a re-encoded state machine)
  are proved to give the same outputs at every clock step after reset, for every input
  sequence, by k-induction. Flip-flops take an `init` value. The producer tries k = 1, 2, …
  with `depth="auto"`. Example: `examples/python/logic_equivalence_counters.py`.
  **Invariants**: when states that are never reached break the step, the certificate can carry
  an invariant (clauses over nets of both netlists); the checker proves that at every step after
  reset the outputs agree and the invariant holds. The producer can find one (random
  simulation, then the Houdini method with the solver). Example: a binary and a one-hot
  counter, where plain k-induction fails for every k.
- New kind: `sparse-system` (`Core.SparseCheck`, `Core.SparseSolve`): the answer of a solver
  for a large sparse symmetric model `K u = f` (finite elements, heat and flow networks) is
  within `|r| / μ` of the exact solution in every entry, and within its limits. The
  certificate holds a rounded Cholesky factor of `K − μ' I`; the checker proves `K` at least
  `μ` stiff by checking that `K − μ I − L Lᵀ` is diagonally dominant
  (`SparseSolve.solveOk_sound`). The work grows with the size of the factor, not with `n²`.
  The Python producer orders the unknowns by nested dissection (no libraries needed). Example:
  a heated plate, `examples/python/sparse_system_plate.py`.
- New native checker `englib-check-fast` (`lake build englib-check-fast`) for the kinds that
  need much computing (today `sparse-system`): their checks import no Mathlib, so they compile
  to machine code in about a minute. A plate with 10,000 unknowns checks in about 15 s.
- New kind: `logic-arithmetic` (`Electronics.Arithmetic`): a netlist computes a formula over
  words of bits (a multiplier gives `a · b`, an adder `a + b`, exactly or modulo `2^n`),
  proved by algebra: each gate becomes a polynomial, and the formula is rewritten from the
  outputs back to the inputs until it is 0 (`Netlist.Arith.arith_sound`). Rules checked on
  small cones of gates (one per full or half adder, found by the Python producer) keep the
  polynomials small: a 64 × 64 array multiplier (24,192 gates) checks in about 80 s, where
  SAT does not finish. Example: `examples/python/logic_arithmetic_multipliers.py`.
- Sixth kind: `feature-control` (`Manufacturing.FeatureControl`), the GD&T frames of a drawing
  checked against a rule set given as data. The rule set names its sources and says whether it
  was checked against the standard; Englib copies no standard. The first rule set,
  `GDT_DATUM_RULES` (which symbols take a datum), comes from a manufacturer's tutorial and is
  marked as not checked against ISO 1101. Example: a bracket, with six refused drawings
  (`examples/python/feature_control_bracket.py`).
- `Core.TriCover`: the checker now proves that the triangles of a `tri-error` mesh do not
  overlap (a straight line separates each pair), so the sums over the triangles are integrals
  over the region. It also refuses a corner in the middle of a side on the edge.
- `Core.TriGoal`: a proved range for one number on a triangle mesh, such as a torsion constant or
  the average stress over a small area (the dual problem, as for `plate-error`). New optional
  `goal` in `tri-error`, and the Python helper `tri_goal`. The model now allows a load on the
  slope, `−div (a ∇u − F) + c u = f`; it is used by the dual problem.
- `tri_error_certificate` accepts any polynomial `g` on the fixed sides, not only linear ones.
- The torsion example now proves the torsion constant J of the angle within about ±5 %, and
  the average stress near the sharp inner corner (where the stress at the corner point itself
  has no upper limit).
- Certificate kind `tri-error`: the error of a finite element solution on a mesh of triangles,
  with a Python producer (`tri_fem`, `tri_grid`, `tri_error_certificate`), a schema, and an
  example: the twist of an angle section, on two meshes.
- `Core.HypercircleTri`: a proved bound on the error of finite elements on a mesh of triangles
  (Prager–Synge). The checker verifies a balanced flux exactly; then the error in energy is at
  most a number it computes with fractions, whatever the true solution. `Core.PolyTri` gives
  the exact integral of a polynomial over a triangle.
- `Core.DivTri`: the divergence theorem on any triangle (the first step towards finite elements
  on triangle meshes). The field must be continuous on the closed triangle; its derivatives need
  only be integrable, so they may blow up near the sides and corners.
- JSON Schemas are now published on the website, at
  `https://englib-community.github.io/Englib/schemas/<kind>.schema.json`, with one combined
  schema for every kind (`englib-certificate.schema.json`, chosen by `kind`). CI checks that
  every kind has a schema, that every example certificate matches it, and that each schema
  lists exactly the fields of the Lean code that reads its kind (`scripts/schemas.py`,
  `scripts/LitFields.lean`).
- The checker now refuses a certificate with a top-level field its kind does not know, such as
  a misspelt `"insulatedx"`. Before, such a field was ignored, so the proof could be about a
  different model than the one meant (`Englib/Cert/Fields.lean`, generated from the schemas).
- Daily usage ([docs/daily-usage.md](docs/daily-usage.md)): check numpy and scipy results in
  one line with the new Python module `englib` (`solve`, `frequencies`, `buckling`, `within`,
  `root`, `linprog`, `ivp`), a decorator for design formulas (`@englib.robust`) and a block
  that checks many results at once (`with englib.checks()`). The same checks from MATLAB and
  Octave (`matlab/+englib`) and Mathematica (`mathematica/Englib.wl`, not tested), through
  `python3 -m englib`. Examples with proved and refused cases in Python, a notebook and
  Octave. The checker's JSON output now has a `summary` of what was proved.
- `mode-frequencies`: a claim can carry a computed mode shape and a lowest MAC. The checker
  proves the mode is alone in its range and the (mass-weighted) MAC with the true mode is at
  least the claimed value (`Core.ModeShape`). Example: the three mode shapes of a frame.
- `plate-error`: a guaranteed range for one number from the solution (`goal`), such as the
  average over a region: the number lies within `η η*` of a value computed exactly, where `η*`
  is the energy bound of a second, dual problem (`Core.PlateGoal`). Example: the average flux in
  the fuel, proved within ±0.4 %.
- `buckling`: claims on the higher buckling factors (`modes`): factor number `k` lies in a given
  range, proved by counting negative pivots (`ModeCount.card_buckle`,
  `Cert.Core.BucklingModes`). Example: the first three buckling loads of a pinned column with
  8 beam elements, next to Euler's values.
- `buckling`: a claim can carry a computed buckled shape and a lowest MAC (weighted by the
  stiffness). The checker proves the shape is that close to the true one
  (`VerifiedBucklingModes.shape`). Example: the first three shapes of the column, MAC at least
  0.999999999998.
- `plate-error`: plates of several materials. `a`, `c` and the load can be given per cell
  (`aCells`, `cCells`, `fCells`). The exact solution only needs to be smooth inside each cell,
  with the same value and flow on both sides of each cell edge, so the jump in slope at a
  material boundary is covered. Example: a fuel region next to a reflector (bound 41 % above
  the true error on a 6 × 6 grid).
- `plate-error`: a term `c u` (`c ≥ 0`): one-group neutron diffusion with a source, cooling
  fins. Example: a quarter of a subcritical block by symmetry (two edges with no flow).
- `plate-error`: each edge is either held at a given value `g` or insulated (no flow). Example:
  a plate with its left edge against insulation, the others at 20 °C.
- `Core.Poly2`, `Core.Hypercircle2` and the certificate kind `plate-error`: finite element error
  bounds on a rectangle in 2D (`−a Δu = f`, `u = 0` on the edges). The producer gives a balanced
  flux; the checker proves that the energy of the error is at most `tol²` for every smooth exact
  solution. It needs a smooth exact solution, so `f = 0` at the corners. Example: heat in
  a steel plate, 8 × 6 cells, with a known exact solution: the bound is 0.4 % above the true
  error.
- `Core.ModeCount`, `Core.ModeBasis` and the certificate kind `mode-frequencies`: frequency number
  `k` of a structure lies in a given range, proved by counting negative pivots of `K − σ M`
  (Sylvester's law of inertia); a full set of modes exists (spectral theorem). Example: the three
  frequencies of a frame, each within 1 %.
- Fault trees: "at least `k` of `n`" gates (for example 2-out-of-3 voting), with inputs that can
  be whole sub-trees, with and without independent failures. Example: a protection system with
  three sensors.

### Added
- `Core.Krawczyk` and the certificate kind `equations`: a program's solution of several equations
  at once (a pipe network, a power grid) is checked with the Krawczyk test. If it passes, the box
  around the solution holds exactly one solution, for every value of the parameters in their
  ranges. Wide parameter ranges are cut into pieces, each with its own box. Examples: three
  reservoirs joined at one junction (4 boxes), and the voltage at a load fed by one line, where a
  second, collapsed solution exists outside the box.
- `examples/python/new_checks_by_field.py`: one example per field for the newer checkers
  (`fault-tree`, `frequency-bands`, `bar-error`, `equations`), from a MEMS sensor to a bond
  yield, with invalid cases that are refused.
- `Core.FaultTree` and the certificate kind `fault-tree`: the probability of a system failure
  is at most a limit, from ranges for the probabilities of its basic events. Independent events
  use the product rule; otherwise the bounds hold whatever the dependence. Example: loss of
  cooling in a plant, with and without the assumption of independent failures.
- Certificate kind `design-code`: checks copied from a cited law or standard (issuer, edition,
  clause, country), proved for every input in range and returned as a compliance claim
  (`Core.Compliance`). The verdict always asks for a review of the copy. Example: the design
  pressure of a US gas pipeline (49 CFR 192.105), marked as needing review.
- `Core.Poly` (polynomials with exact integrals), `Core.Hypercircle` and the certificate kind
  `bar-error`: a finite element solution of `−a u'' + c u = load` on a bar is within a bound of
  every exact solution, at every point (Prager–Synge). The checker builds the balanced flux
  itself. Example: a heated rod between two walls.
- `Core.Modes` and the certificate kind `frequency-bands`: every natural frequency of a structure
  is above a limit and outside bands where something shakes it (a fan, footsteps), proved with
  exact fractions for every mode, without computing a frequency. Example: a three-storey frame
  with a fan on its roof.
- Electrical: AC power flow (`Electrical.Power.PowerFlow`, kind `ac-power-flow`): for every
  load in its range, exactly one set of bus voltages in a box around a solver's answer solves
  the AC power-flow equations (slack, PQ and PV buses; Krawczyk test). The checker builds the
  equations itself; they are proved equal to the powers of `ACGrid`. Producer
  `power_flow_certificate`, example `examples/python/power_flow.py`.
- A field's checker may import the checkers of `Cert/Core/` (to share their diagnostics).
- Aerospace: four new kinds. `glide-reach` (reach of a glide from a height), `true-airspeed`
  (true airspeed under a limit, worked in squares), `rocket-delta-v` (speed gain of a stage from the
  rocket equation, exponential bounded exactly) and `escape-speed`. Producers in
  `englib_cert.aircraft_checks`, example `examples/python/aircraft_checks.py`.
- Industrial biotechnology: new models `EnzymeStability`, `YieldBalance`, `Diafiltration` and
  `ColumnCapacity`, and four new kinds: `enzyme-activity`, `yield-balance`, `diafiltration` and
  `column-capacity`. Producers in `englib_cert.biofactory_checks`, example
  `examples/python/biofactory_checks.py`.
- Biomedical: three new kinds. `infusion-dose` (an infusion pump gives a dose in a range),
  `dye-dilution` (a flow by indicator dilution, cardiac output or discharge, in a range) and
  `ultrasound-echo` (the share of ultrasound sent back at a border). Producers in
  `englib_cert.biomedical_checks`, example `examples/python/biomedical_checks.py`. Models only,
  not medical advice.
- Environmental biotechnology: three new kinds. `lagoon-outflow` (a well-mixed lagoon meets a
  target, for a detention time and any longer one), `detection-limit` (a sensor or an assay
  detects a concentration, with the factor of the method carried by the certificate) and
  `light-depth` (enough light reaches a depth, Beer–Lambert). Producers in
  `englib_cert.bioprocess_checks`, example `examples/python/bioprocess_checks.py`.
- Biomedical: four new kinds. `stimulus-current` (strength-duration threshold within a
  stimulator's limit), `muscle-force` (static lever of a joint), `cardiac-output` (Fick principle)
  and `heart-rate-range` (every beat of a recording in a range). Producers in
  `englib_cert.body_checks`, example `examples/python/body_checks.py`. Models only, not medical
  advice.
- Building: two new kinds. `ventilation-flow` (fresh air meets both the air changes and the air
  per person required) and `egress-width` (exits wide enough for the occupants); the rates and
  widths of the code that applies are carried by the certificate. Producers in
  `englib_cert.building_checks`, example `examples/python/building_services_checks.py`.
- Automotive: four new kinds. `tractive-force` (force at the wheels in a gear), `speedometer-error`
  (true speed with other tyres), `engine-efficiency` (from the specific fuel consumption) and
  `stiff-tie-mass` (mass of a tie of given stiffness). Producers in `englib_cert.car_checks`,
  example `examples/python/car_checks.py`.
- Industrial biotechnology: four new kinds. `monod-growth` (specific growth rate), `binding-fraction`
  (Langmuir binding of a biosensor), `drug-loading` (drug content of nanocarriers) and
  `sustainable-harvest` (harvest within the largest logistic growth). Producers in
  `englib_cert.cell_checks`, example `examples/python/cell_checks.py`.
- Fluids and heat: four new kinds. `lapse-stability` (dry atmospheric stability),
  `microchannel-flow` and `poiseuille-flow` (laminar flow in round channels; the second holds for
  every velocity profile solving the balance) and `upwind-courant` (no new extrema for Courant
  numbers in [0, 1]). Producers in `englib_cert.channel_checks`, example
  `examples/python/channel_checks.py`.
- Chemical: adiabatic flame temperature of methane, hydrogen or carbon monoxide in air
  (`Chemical.FlameTemperature`), bracketed by an exact energy balance with the NASA Glenn
  enthalpies, and three new kinds: `flame-temperature`, `reactor-conversion` (stirred tanks in
  a row or a tube, first order reaction) and `packed-bed` (Ergun pressure drop). Producers in
  `englib_cert.process`, example `examples/python/chemical_process.py`.
- Electronics: three new kinds. `switching-power` (dynamic power of a chip), `solar-efficiency`
  (efficiency and fill factor) and `loop-load` (4–20 mA loop resistance). Producers in
  `englib_cert.chip_checks`, example `examples/python/chip_checks.py`.
- CI: no run for changes that touch only prose (Markdown files, `docs/` except the pages that
  CI checks or builds, changelog fragments, legal files, the other workflows).
- Electronics: three new kinds. `amdahl-speedup` (Amdahl's law), `adc-resolution` (step of an ideal
  converter) and `gate-budget` (error budget of a quantum circuit). Producers in
  `englib_cert.computing_checks`, example `examples/python/computing_checks.py`.
- Control: contraction (`Control.Contraction`, kind `dlti-contraction`): any two motions of a
  Lur'e system whose nonlinearities have slopes within bounds approach each other, for every
  common input; a derivative within bounds gives such slopes.
- Core grouped by method into folders (`Core/Formula/`, `Core/Equations/`, `Core/Linear/`,
  `Core/ODE/`, `Core/FiniteElement/`, `Core/Modes/`, `Core/Structure/`, …), and the checkers
  of `Cert/Core/` with them; modules renamed accordingly (for example `Core.ODECheck` is now
  `Core.ODE.Check`, `Core.Hypercircle` is `Core.FiniteElement.Bar`). Certificate kinds and JSON
  are unchanged.
- Aerospace: new models `TurnRadius` (radius of a level turn), `RocketThrust` (momentum and pressure
  thrust) and `EclipseBattery` (battery energy for an eclipse), and four new kinds: `turn-radius`,
  `rocket-thrust`, `eclipse-battery` and `light-tie` (on `LightTie`). Producers in
  `englib_cert.craft_checks`, example `examples/python/craft_checks.py`.
- Environmental biotechnology: four new kinds. `screening-hits` (chance of a hit),
  `chemostat-biomass` (steady biomass without washout), `pest-balance` (pest level held by a natural
  enemy) and `particle-diffusion` (Stokes–Einstein, with `π` bounded). Producers in
  `englib_cert.ecology_checks`, example `examples/python/ecology_checks.py`.
- Environmental: three new kinds. `plume-ground` (Gaussian plume concentration on the ground at
  most a limit, for an effective height and any taller one), `landfill-life` (years until a
  landfill is full, with any larger share recycled) and `energy-payback` (payback time and
  energy returned by a device). Producers in `englib_cert.environment_checks`, example
  `examples/python/environment_checks.py`.
- Physical constants: new module `Core.Constants` with the seven defining constants of the SI as
  exact fractions (BIPM, SI Brochure, 9th edition, Table 1), the Faraday and molar gas constants
  (exact products), standard gravity (3rd CGPM, 1901), and the Stefan–Boltzmann constant, exact
  over `ℝ` with rational bounds on both sides. The speed of light and the Boltzmann constant are
  proved equal to Physlib's. Checks that took a constant as input now use these values, and their
  certificates no longer carry it: `clock-bias` (`lightSpeed`), `particle-diffusion`
  (`boltzmann`), `reverse-osmosis` (`gasConstant`), `electrowinning-mass` (`faraday`),
  `confinement-energy` (`planck`), `coulomb-blockade` (`charge`, `boltzmann`) and
  `planet-temperature` (`sigma`).
- Fix: `radiation-loss` used the rounded CODATA value of `σ`, which is slightly below the exact
  one, so a claimed upper bound on the loss could be too low by a few parts in 10¹¹. It now checks
  the claim at both bounds of the exact `σ`, and its theorem is about the exact value.
  `Radiation.stefanBoltzmann` is deprecated.
- Manufacturing: four new kinds. `casting-riser` (Chvorinov's rule), `order-cost` (ordering and
  holding cost), `equipment-effectiveness` (OEE) and `box-stack` (load on the bottom box). Producers
  in `englib_cert.factory_checks`, example `examples/python/factory_checks.py`.
- Other engineering: new models `FieldCapacity`, `StrainGauge`, `Rtd`, `Chute` and `Tractive`,
  and five new kinds: `field-capacity`, `strain-gauge`, `rtd-temperature`, `chute-slide` and
  `drawbar-power`. Producers in `englib_cert.farm_checks`, example
  `examples/python/farm_checks.py`.
- Other engineering: three new kinds. `drying-water` (water removed by drying, wet basis),
  `wheatstone-bridge` (output of a bridge in a range) and `silo-pressure` (Janssen pressure at
  every depth down to a given one). Producers in `englib_cert.agri_instrument`, example
  `examples/python/farm_instrument_checks.py`.
- Industrial biotechnology: three new kinds. `enzyme-rate` (Michaelis–Menten rate at a
  substrate concentration and every higher one), `fermenter-productivity` (product per time
  counting the turnaround) and `downstream-recovery` (overall yield of purification steps).
  Producers in `englib_cert.fermentation`, example `examples/python/fermentation_checks.py`.
- Documentation: the tables of modules in `docs/fields/` are generated by
  `scripts/field_tables.py` (run by `scripts/regen.py`) from a `## Summary` section in each
  module's docstring (`- Contents:`, `- Results:`), so a new module edits no shared page. Each
  module is listed on the page of its folder: the catalogs of bolts, fits, tools and steel
  profiles move from Core to Mechanical and Civil, crane lifts to Civil and machine capability to
  Manufacturing. The page of the checkers lists every checker module with the kinds it reads,
  linked to their pages.
- Materials: four new kinds. `space-charge` (Mott–Gurney current), `elastic-strain` (Hooke's law
  under three principal stresses), `carrier-density` (doped semiconductor, with an exact square
  root bound) and `hall-petch` (yield stress from grain size). Producers in
  `englib_cert.film_checks`, example `examples/python/film_checks.py`.
- Finance: three new kinds. `bond-price` (a bond is worth at least a price at a yield and any
  lower one), `capital-ratio` (capital at least a minimum share of risk-weighted assets, with
  the weights and minimum carried by the certificate) and `endowment-spending` (a fund keeps
  its value under a spending rule). Producers in `englib_cert.finance_checks`, example
  `examples/python/finance_checks.py`.
- Control: controllers as implemented. `Control.FixedPoint` and kind `fixed-point-controller`:
  a state feedback computed with integers (quantised readings, integer gains and accumulator,
  rounded command) keeps every state within its bound and every reading and accumulator
  within its integer type, at every step, proved over the reals. `Control.ResponseTime` and
  kind `response-time-jitter`: from a bound on the response time of the control task to the
  delays of the loop (the latest command ready is applied), stable for every sequence of
  response times up to the bound.
- Aerospace: three new kinds. `breguet-range` (an aircraft flies at least a distance, with exact
  logarithm bounds), `orbit-transfer` (the two pushes of a Hohmann transfer fit the push
  available; `Transfer.deltaV`, with `IsEllipse.low_eq` and `high_eq`) and
  `stagnation-temperature` (the air stopped on the nose stays below a limit at every Mach
  number up to the one given). Producers in `englib_cert.flight`, example
  `examples/python/flight_performance.py`.
- Fluid and thermal: three new kinds. `vortex-shedding` (wind cannot set a cylinder into
  resonance, with a margin), `pipe-insulation` (heat lost per metre of an insulated pipe, with
  a warning below the critical radius; `Conduction.lossPerLength`) and `venturi-flow` (a
  flowmeter passes a flow between two values). Core: exact square root bounds
  (`Core.Elementary.Sqrt`), now used by `orbit-transfer` too. Producers in
  `englib_cert.fluid_checks`, example `examples/python/fluid_heat_checks.py`.
- Core: ideal gases with heat capacities that change with temperature (`Core.Gas`): NASA Glenn
  polynomials, with the enthalpy proved to be the antiderivative of the heat capacity and the
  entropy that of `c_p/T`, and exact bounds at any rational temperature; the coefficients of
  N₂, O₂, Ar, CO₂, H₂O, CO, H₂ and CH₄ from NASA TP-2002-211556, checked against its Table B1
  (`Core.Gas.Nasa`); ideal mixtures (`Core.Gas.Mixture`). New kind `gas-heating` (heat and
  entropy change of a gas mixture flow), producer `gas_heating_certificate`, example
  `examples/python/gas_heating.py`.
- Maritime: new models `DiveDepth`, `Endurance` and `Mooring`, and four new kinds: `wave-speed`
  (on `Waves`), `dive-depth`, `fuel-range` and `mooring-wind`. Producers in
  `englib_cert.harbour_checks`, example `examples/python/harbour_checks.py`.
- Fluids and heat: four new kinds. `radiation-loss` (net radiation from a hot surface),
  `drag-power` (power against drag), `settling-capture` (Stokes settling in a tank) and
  `reverse-osmosis` (membrane flux against the osmotic pressure). Producers in
  `englib_cert.heat_flow_checks`, example `examples/python/heat_flow_checks.py`.
- Building: new models `RainHarvest`, `HotWater` and `SolarGain`, and four new kinds:
  `rain-harvest`, `hot-water`, `solar-gain` and `cost-index` (on `CostIndex`). Producers in
  `englib_cert.house_checks`, example `examples/python/house_checks.py`.
- Other engineering: four new kinds. `calibration-line` (two-point calibration over a span),
  `packing-density` (bulk density and void ratio), `instrument-lag` (first-order settling, with the
  exponential bounded exactly) and `froude-model` (Froude similarity of scale models). Producers in
  `englib_cert.instrument_checks`, example `examples/python/instrument_checks.py`.
- Schemas: counts in the kinds `adc-resolution`, `box-gap`, `box-stack`, `gate-budget`,
  `insurance-pool`, `lighting-count`, `piezo-stroke`, `savings-goal` and `screening-hits` are
  integers, as their checkers read them; the schemas asked for fractions.
- Documentation: the list of kinds in `docs/certificate-kinds.md` is generated
  (`scripts/kinds_index.py`): all 185 kinds instead of 150, each linked to its page, with the
  Python examples that call one of its producers. The producer table of `englib_cert` is more
  exact: a producer is found through the private helpers it calls, and a field name such as
  `"tolerance"` no longer makes a function look like a `tolerance` producer.
- Documentation: `docs/certificate-format.md` (4,500 lines) is split into one page per kind,
  `docs/kinds/<kind>.md`, each starting with the kinds it documents and what they claim. The
  table of kinds is generated from those pages by `scripts/kinds_index.py` (run by
  `scripts/regen.py`), grouped by field, and now lists all 185 kinds; the hand-kept table missed
  28 and linked `truss-equilibrium` to the wrong section. The website has a page per kind.
- Communications: three new kinds. `radio-link` (a free-space link budget by Friis, with
  `Radio.friis`, at a distance and every shorter one), `nyquist-rate` (a bandwidth carries a bit
  rate) and `link-window` (a sliding window keeps a link busy). Producers in
  `englib_cert.link`, example `examples/python/link_checks.py`.
- Geomatic: new models `Curvature` (levelling correction), `Horizon` (distance to the horizon) and
  `Overlap` (forward overlap of aerial photographs), and four new kinds: `mercator-scale` (on
  `Mercator`, with exact cosine bounds), `curvature-correction`, `horizon-range` and
  `photo-overlap`. Producers in `englib_cert.mapping_checks`, example
  `examples/python/mapping_checks.py`.
- Materials: three new kinds. `weibull-survival` (a brittle part holds with at least a chance,
  for any smaller volume and lower stress), `creep-strain` (Kelvin–Voigt creep stays below a
  strain until a time) and `composite-modulus` (Reuss and Voigt estimates, which bracket the
  modulus of any arrangement by Hill's theorem). Producers in `englib_cert.material_strength`,
  example `examples/python/material_checks.py`.
- Core: measurement uncertainty (`Core.Formula.Uncertainty`, kind `measurement-uncertainty`),
  following the GUM (JCGM 100:2008) but without its first-order approximation: the mean square
  deviation of a result is at most `(Σ Lᵢ uᵢ)²` whatever the correlations, with `Lᵢ` the exact
  slope bounds of the model over the input ranges; for a linear model with independent inputs,
  the GUM formula `Σ cᵢ² uᵢ²` exactly. Producer `measurement_uncertainty_certificate`, example
  `examples/python/measurement_uncertainty.py`.
- Resources: three new kinds on existing models: `electrowinning-mass` (Faraday's law, the
  constant carried as data), `wash-stages` (cross-current washing) and `dry-slope` (dry infinite
  slope). Producers in `englib_cert.metal_checks`, example `examples/python/metal_checks.py`.
- `docs/methods.md`: which Core method to build on for each kind of question, and which kind to
  copy. `scripts/new_kind.py` starts a new certificate kind as a copy of an existing one, in new
  files only.
- Shared lists removed, so that separate teams adding modules or examples never edit the same
  file: each model states its ANZSRC field in its own docstring (`## Field`; the module list left
  `docs/classification.json`), each Python example names its topic in its own docstring
  (`Topic: ...`, and `Question: ...` when it does not open with one), and each change adds a
  fragment in `changelog.d/` instead of editing `CHANGELOG.md` (`scripts/changelog.py --release`
  assembles them).
- Finance: four new kinds. `savings-goal` (compound interest reaching a goal), `forward-rate`
  (interest rate parity), `carbon-abatement` (a project paying at a carbon price) and
  `insurance-pool` (variance of the average loss of a pool). Producers in
  `englib_cert.money_checks`, example `examples/python/money_checks.py`.
- Nanotechnology: three new kinds. `chip-yield` (share of dies free of defects, Poisson model,
  for a die and any smaller one), `cantilever-frequency` (a beam fixed at one end vibrates at
  least at a frequency) and `mass-sensor` (the mass added on a resonator from its frequencies,
  with `π` bounded on both sides). Producers in `englib_cert.nano_checks`, example
  `examples/python/nano_checks.py`.
- Nanotechnology: four new kinds. `crystal-size` (Scherrer), `box-gap` (quantum confinement),
  `specific-surface` (surface per mass of spheres) and `tunnel-current` (exponential decay across a
  gap, bounded exactly). Producers in `englib_cert.nanoscale_checks`, example
  `examples/python/nanoscale_checks.py`.
- Communications: new models `Queue` (M/M/1 delay, Little's law), `Repetition` (triple repetition
  code, never worse than one copy) and `Aloha` (pure ALOHA, at most 1/(2e)), and four new kinds:
  `queue-delay`, `repetition-code`, `aloha-throughput` and `quantise-error` (on `Signal.Digital`).
  Producers in `englib_cert.network_checks`, example `examples/python/network_checks.py`.
- Resources: two new kinds. `cutoff-grade` (rock that pays for its processing) and
  `oxide-reduction` (Ellingham: the temperature from which a reduction can run). Producers in
  `englib_cert.ore_checks`, example `examples/python/ore_checks.py`.
- Environmental: four new kinds. `fuel-co2` (CO₂ from burning a fuel within a cap),
  `planet-temperature` (radiative balance), `oxygen-sag` (Streeter–Phelps deficit at a travel
  time, exponentials bounded exactly) and `recycling-cap` (upper bound of the use recycling gives).
  Producers in `englib_cert.planet_checks`, example `examples/python/planet_checks.py`.
- Environmental: new models `BoxModel` (urban air), `LakeBalance` (pollutant in a mixed lake),
  `CarbonNitrogen` (compost blends) and `CancerRisk` (excess risk from a chronic exposure), and
  four new kinds: `box-model`, `lake-balance`, `carbon-nitrogen` and `cancer-risk`. Producers in
  `englib_cert.pollution_checks`, example `examples/python/pollution_checks.py`.
- Geomatic: four new kinds and a model. `trilateration` (a point fixed by three distances),
  `clock-bias` (receiver clock error from a pseudorange), `map-area` (ground area from a map) and
  `slope-reduction` (horizontal distance from a slope distance, new model
  `Englib.Geomatic.SlopeDistance`). Producers in `englib_cert.position_checks`, example
  `examples/python/position_checks.py`.
- Electrical: two new kinds. `transformer-efficiency` (efficiency at a load, and at the best load)
  and `hydro-power` (small hydro plant with pipe losses, and its best flow). Producers in
  `englib_cert.power_checks`, example `examples/python/power_checks.py`.
- Chemical: four new kinds. `step-response` (share of a first-order change made after a time),
  `combustion-air` (air ratio of a burner), `capture-intensity` (CO₂ per useful MWh with carbon
  capture) and `treatment-train` (overall removal of stages in series). Producers in
  `englib_cert.process_checks`, example `examples/python/process_checks.py`.
- Python package `englib_cert`: the producers moved out of one 6,947-line `__init__.py` into one
  module per field (`control.py`, `civil.py`, …) and `_common.py` for the shared helpers. Each
  module lists its exports in `__all__`, and `__init__.py`, with its table of producers by kind,
  is generated by `scripts/py_exports.py` (run by `scripts/regen.py`). Every name importable from
  `englib_cert` before still is, except standard-library names that leaked through it
  (`Fraction`, `Path`, …: import them from the standard library).
- Nanotechnology: new models `CoulombBlockade`, `Laplace` and `Deposition`, and four new kinds:
  `confinement-energy` (on `SizeEffects`), `coulomb-blockade`, `laplace-pressure` and
  `film-thickness`. Producers in `englib_cert.quantum_checks`, example
  `examples/python/quantum_checks.py`.
- Communications: four new kinds. `eirp-limit` (EIRP within a limit), `far-field` (Fraunhofer
  distance), `diffusion-time` (time of a molecular message) and `orbit-period` (period of a
  circular orbit, with `π` bounded). Producers in `englib_cert.radio_checks`, example
  `examples/python/radio_checks.py`.
- Mechanical: steam (Rankine) cycles (`Mechanical.Thermal.Rankine`, kind `rankine-cycle`): pump,
  boiler, turbine with a wet outlet and condenser, with the water and steam values of
  IAPWS-IF97. Proves that the net power and the efficiency are at least those claimed, that the
  entropy does not fall in the turbine nor in the pump, and that the energy balance closes.
  Producer `rankine_cycle_certificate`, example `examples/python/rankine_cycle.py`.
- Finance: new models `RealRate` (Fisher), `Portfolio` (two-asset variance, diversification never
  adds risk) and `ExpectedLoss` (PD × LGD × EAD), and four new kinds: `real-rate`,
  `portfolio-risk`, `expected-loss` and `compound-return` (on `Returns`). Producers in
  `englib_cert.rate_checks`, example `examples/python/rate_checks.py`.
- Chemical: four new kinds. `reactor-temperature` (steady cooled stirred tank), `sludge-age`
  (activated sludge age and food-to-microorganism ratio), `battery-pack` (energy and running time)
  and `stream-mix` (two streams mixed). Producers in `englib_cert.reactor_checks`, example
  `examples/python/reactor_checks.py`.
- Documentation: `examples/README.md` keeps only the general text (languages, the corpus, writing a
  producer, the notebook); each example's docstring and the generated
  `docs/examples-by-problem.md` describe the examples. The build and checker details of
  `README.md` move to `docs/architecture.md`.
- Compliance with transcribed regulations, the jurisdiction as data, each read from its published
  text and cited by clause (not yet reviewed by a lawyer):
  - `Environmental.AirQuality` and the kind `air-quality`: limit values of ambient air quality,
    EU Directive (EU) 2024/2881, Annex I, Section 1, Tables 1 and 2 (PM2.5, PM10, NO₂, SO₂,
    benzene);
  - `Environmental.DrinkingWater` and the kind `drinking-water`: parametric values of drinking
    water, EU Directive (EU) 2020/2184, Annex I, Part B (nitrate, nitrite and their combined
    condition, arsenic, antimony, benzene, lead with its 2036 transition);
  - `Mechanical.NoiseExposure` and the kind `noise-dose`: permissible noise exposure, US
    29 CFR 1910.95, Table G-16 and footnote 1, read conservatively between table rows.
  Producers in `englib_cert.regulation_checks`, example `examples/python/regulation_checks.py`.
- Environmental biotechnology: new models `Wetland` (treatment wetlands), `Langmuir`
  (biosorption), `SterileInsect` (sterile insect releases) and `Biofilter` (residence time and
  loading), and four new kinds: `wetland-outflow`, `langmuir-uptake`, `sterile-release` and
  `biofilter-load`. Producers in `englib_cert.remediation_checks`, example
  `examples/python/remediation_checks.py`.
- Automotive: new models `Rollover` (static rollover threshold), `CrashPulse` (mean deceleration
  over a crush), `Regen` (regenerative braking) and `ChargeTime` (charging time), and four new
  kinds: `rollover-threshold`, `crash-pulse`, `regen-energy` and `charge-time`. Producers in
  `englib_cert.road_checks`, example `examples/python/road_checks.py`.
- Maritime: four new kinds. `passage-time` (arrival with a current), `ballast-capacity`
  (submersible ballast), `hover-cushion` (cushion pressure) and `brake-power` (installed power
  against resistance and efficiencies). Producers in `englib_cert.sea_checks`, example
  `examples/python/sea_checks.py`.
- Mechanical: shafts under bending, torsion and axial force (`Mechanical.Strength.ShaftStress`,
  kind `shaft-strength`): the von Mises stress of a round shaft, solid or hollow, is within the
  allowed stress at every point of every section listed, from an exact test with a proved lower
  bound of `π`. A refusal names the section and the outer diameter that would pass. Producer
  `shaft_strength_certificate`, example `examples/python/shaft_strength.py`.
- Maritime: three new kinds. `trim-change` (weights loaded, unloaded or moved change the trim by
  at most an amount), `hull-girder` (bending stress in every load case, with the values of the
  class rules carried by the certificate) and `voyage-fuel` (fuel for a voyage by the cube law,
  at the speed and any lower one). Producers in `englib_cert.ship`, example
  `examples/python/ship_checks.py`.
- Building: three new kinds. `lighting-count` (lumen method), `crew-duration` (work shared by crews)
  and `earned-value` (forecast cost at completion). Producers in `englib_cert.site_checks`, example
  `examples/python/site_checks.py`.
- Materials: four new kinds. `lattice-match` (Vegard's law against a substrate), `wood-shrinkage`
  (shrinkage on drying below fibre saturation), `stretch-resistance` (resistance of a stretched
  conductor) and `piezo-stroke` (stroke of a piezoelectric stack). Producers in
  `englib_cert.solid_checks`, example `examples/python/solid_checks.py`.
- Geomatic: three new kinds. `levelling-loop` (a levelling loop closes within `c √L`, with the
  coefficient of the specification carried by the certificate), `helmert-fit` (a plane Helmert
  transformation maps every control point within a tolerance) and `ground-sample` (the ground
  sample distance of an aerial camera, at a height and any lower one). Producers in
  `englib_cert.survey`, example `examples/python/survey_checks.py`.
- Tests: the 3,292-line `Tests/Smoke.lean` is split into one file per topic (`Tests/LQR.lean`,
  `Tests/SlidingMode.lean`, …; sections that use each other's definitions stay together), so
  separate teams add tests without editing one shared file, and each file builds in parallel.
- Biomedical: four new kinds. `dose-accumulation` (peaks of repeated doses), `implant-share` (stress
  shielding), `bone-strain` (strain inside a band given with the certificate) and `bioprint-shear`
  (wall shear in a printing nozzle, with π bounded exactly). Producers in
  `englib_cert.therapy_checks`, example `examples/python/therapy_checks.py`.
- Automotive: three new kinds. `ev-range` (an electric car's range at a steady speed and every
  lower one), `cornering` (a flat curve without sliding or tipping, saying which comes first)
  and `road-power` (power at the wheels for a speed on a level road). Producers in
  `englib_cert.vehicle`, example `examples/python/vehicle_checks.py`.
- Mechanical: new kind `betz-limit` (a power claimed for a wind rotor is not above the Betz limit).
  Producer in `englib_cert.wind_checks`, example `examples/python/wind_checks.py`.
- Electrical: four new kinds. `plate-capacitor`, `dc-motor-speed` (speed under a load torque, and
  the largest power), `load-power` (source with internal resistance) and `line-loss` (losses from
  active and reactive power). Producers in `englib_cert.wiring_checks`, example
  `examples/python/wiring_checks.py`.
- Manufacturing: four new kinds. `build-time` (additive layers), `machining-cost` (cutting speed with
  Taylor's tool life, and the best speed), `lithography-resolution` (Rayleigh resolution and depth
  of focus) and `gauge-temperature` (measuring away from the reference temperature). Producers in
  `englib_cert.workshop_checks`, example `examples/python/workshop_checks.py`.

## [0.7.0] - 2026-12-06

This version checks harder, more realistic results. Formulas can now take inputs with ranges,
tables and smooth charts of one or two inputs, and angles. Trajectories of systems that swing,
drain or stiffen can be checked over whole ranges of parameters. Every field has at least three
advanced examples (111 in all). In all: 1821 theorems (1460 in 0.6.0) and 112 certificate kinds
(103 in 0.6.0). **No independent engineer has reviewed the new models.** Certificates for 0.6.0
still work.

### Added
- Certificate kinds `root` (root of an equation).
- Certificate kinds `buckling` (buckling load factor).
- [Advanced checks by field](docs/advanced-checks.md): at least three advanced examples in every
  field, 111 in all (medicine, chemistry, radio, electronics, rivers, ships, mines and more).
- Certificate kinds `potential-network` (networks from solver output).
- Certificate kinds `robust` (robust formula check).
- Certificate kinds `combinations` (load combinations).
- Certificate kinds `linear-system` (linear system error bound), `plastic-collapse` (plastic collapse), `lp-optimal` (optimal plan).
- Foundations for realistic checks: `Core.VerifiedSolve` (error bound of an approximate linear solve, as
  computed in floating point), `Core.LinearProgram` (optimality certificates), `Core.Energy`
  (Maxwell–Betti, minimum potential energy, Clapeyron), `Core.LimitAnalysis` (bound theorems of plastic
  collapse).
- `Core.Envelope` (worst case over all load combinations, reached by one of them; superposition) and
  `Core.Interval` (interval arithmetic with proofs).
- `Core.Formula` and the certificate kind `robust`: a design formula checked for every value of its
  inputs in their ranges, with examples in eight fields.
- `robust` formulas can use square roots, `exp` and `log`, and the proof covers every real input
  value. `Core.ExpBounds` gives exact fractions just below and above `exp` and `log`.
- `robust` cuts the input ranges into smaller pieces when the first range is too wide (optional
  `split`, default 12 levels, at most 4096 pieces), with a proof that this is sound.
- `Core.Root` and the certificate kind `root`: a solver's answer to a nonlinear equation (friction
  factor, rate of return, balance temperature) lies in a proved range.
- `Core.Stability` (energy criterion; positive definiteness by an exact `LDLᵀ` factorisation) and
  the certificate kind `buckling`, which brackets the critical load factor.
- `robust` and `root` formulas can use `sin`, `cos` and `π`. `Core.TrigBounds` gives exact
  fractions within about `10⁻¹⁹` of `sin`, `cos` and `π`, with proofs.
- `Core.Derivative`: the derivative of a formula, by the usual rules, with a proof that it is the
  derivative. A `root` certificate with `"unique": true` uses it to prove that the root is the
  only one in its range.
- `buckling` has an optional second-order check: the sway under a side load or an initial
  crookedness at a load level, which is the only solution since the structure is stable there.
- `Core.Table`: tables read by linear interpolation, with exact ranges and a proof that the
  interpolation is continuous. `robust` and `root` formulas can read tables; a range outside the
  table is refused.
- The checker starts about six times faster (from about 15 s to about 2.5 s on a slow machine):
  its code moved from `CheckCert.lean` to `Englib/Cert/Check.lean`, compiled once by
  `lake build` instead of at every run.
- `trajectory` can find its own coordinates for systems that swing (`"findCoordinates": true`):
  from the system near its first state, it finds a measure of error that shrinks as fast as
  possible (a Lyapunov "bowl"), then proves every step in it. The solver no longer has to supply
  them. Example: a quarter car (body and wheel, a damper that wears), checked for 2 s.
- Trajectories on cubic paths (`Core.ODEPath`): each step is a cubic curve through the start,
  middle and end states, with a cubic part the checker chooses from the slopes at both ends.
  Without middle states, the checker takes the middle from those slopes too. The miss of each
  step can be bounded on up to 16 pieces (`DefectCut`), and the checker cuts only while that
  helps. The damped spring's proved error went from 0.026 to 0.0015 with the same 100 steps; the
  suspension's from 1.86 to 1.22. Checks take about twice as long.
- Tables read on smooth curves (`Core.Curve`, formula `curve`): points with values and slopes,
  joined by cubic pieces (cubic Hermite). Ranges come from each piece's control values, cut to
  the part being read, so they are exact at the ends and get tight on small ranges; slopes too,
  from the control values of the part. Continuity is proved as well. Python: `curve()`, with `monotone_slopes()` for a curve that does
  not overshoot. Example: a pump read on its maker's curve at a varying speed.
- `robust` pins inputs (`Core.Pin`): where the formula only rises or only falls in an input,
  that input is fixed at the end of its range where the formula is lowest (for the lower limit)
  or highest (for the upper one), so it needs no cutting. A seven-input formula that was refused
  before now passes in about 2 s. Example: a strain-gauge amplifier with seven varying parts.
- `trajectory` finds new coordinates again along the way, when a step fails or its error grows,
  and carries the error over to them with a proof. This lets a system that slowly changes pass:
  example, a water tower swaying while its tank drains for one minute.
- `robust` also pins an input when the logarithm of a positive formula only rises or only falls
  in it (`Formula.logOf`: products become sums, `log (x e^(−x y)) = log x − x y`), with a proof.
  A six-input product with its peak inside the ranges, refused before after up to 4 minutes, now
  passes in about 4 s within 0.03 % of the true peak. Examples: a machine shaking near resonance,
  and a solar panel at its best voltage.
- `Core.Curve2`: tables of two inputs read on smooth curves (a maker's chart with one smooth
  curve per speed or temperature), with proved bounds of the value and of its slopes along both
  inputs on any box, and a proof that the table has no jumps. Formulas take it as `curve2`; in
  Python, `curve2(f, g, xs, ys, values)` builds it from a grid. Example: a pump that must beat
  the pipes for every flow and speed.
- An even power of a range that holds both signs is never below 0 (`Formula.powI`): before, a
  square such as `(k − m w²)²` could get a range below 0, and a square root of it was refused.
- `trajectory` keeps new coordinates when errors grow more slowly in them, not only when the
  step ends with a smaller error. A change costs a little once, and a slower growth pays on every
  later step. A system that gets much stiffer within each swing now passes: a machine on a rubber
  mount that is 13 times stiffer when pressed 1 cm (refused before at step 237, now within
  0.003 cm). The defects are computed once per step and reused when coordinates are tried.
- `Core.ODEMatrix`: trajectories in new coordinates without rewriting the equations. On each step
  the checker builds the table of slope ranges once and turns it into the table `Q S P`; each
  equation gets its own defect, combined by Pythagoras. A four-value system is now checked in
  seconds instead of more than ten minutes, and the spring's error bound is about half as large.
- `root` with `"unique": true` no longer gives up when the slope range on the whole box contains
  0: it cuts the box into pieces (up to `split` times in half, default 12) and shows the same sign
  on every piece, from the slope or the derivative. Proved: the formula then only rises (or only
  falls) across all the pieces. Example: the food level at which bacteria grow fast enough (Monod
  curve), for wide ranges of the growth constants.
- `Core.MeanValue`: a second range for formulas, from the value at the centre of the box plus
  each input's slope range times its distance from the centre. When an input appears twice, it is
  much tighter: `x − x` gets exactly `0`, and `x (1 − x) ≤ 0.2501` now passes with 256 pieces
  instead of about 5,000. `robust` keeps the overlap of both ranges.
- `Core.Table2`: tables of two inputs (a chart with one curve per value of a second input), read
  by straight lines along each row and between rows. Proved: the value stays within the ranges of
  the rows in use, and it is continuous in both inputs. Its slopes are bounded too (along each row,
  and between neighbouring rows), so `root` can prove a root is the only one, and `trajectory` and
  the mean-value range can use these tables. Examples: a heat pump's power by outdoor and water
  temperature, and where a fan settles on its duct at any speed.
- `robust` now cuts the input whose cut narrows the result most, not the widest one.
- `atan` and `asin` in formulas, with proved bounds (`tan` and `acos` in Python). Tighter ranges
  for `sin` and `cos` near their peaks.
- `Core.Slope`: the range of the rise over run of a formula between any two points, with a proof
  (mean value theorem; tables use their segment slopes). A `root` certificate with tables can now
  prove its root is the only one.
- `Core.ODE`, `Core.ODECheck`: every true solution of `x' = F(t, x, p)` stays within the
  Grönwall bound of a solver's path. Two versions: a Lipschitz bound for any norm, and a one-sided
  rate for the largest-component norm, which lets errors shrink in systems that damp them. The
  defect and the rate of each step come from formula ranges and slope ranges.
- `Core.ODEEuclid`, `Core.ODECoord`: trajectories measured as one length (Pythagoras), in new
  coordinates `x = P w` given by the solver and checked (`P Q = I`); formulas can be rewritten in
  them (`Formula.subst`). Errors of systems that swing now shrink when the swing dies out.
- `Core.ODEPath`: paths drawn as parabolas through the start, middle and end of each step. The
  miss of the path shrinks with the square of the step, so far fewer steps are needed (the damped
  spring: 100 checked steps instead of 1,000). A parabola stays within its ends widened by a
  quarter of its bend, on the side it bends to.
- Certificate kind `trajectory`: a solver's path checked for a whole range of parameters, with
  limits on the state, optional new coordinates for systems that swing, and optional middle states (examples: a draining
  tank, a spent-fuel pool heating up, a house cooling at night, a damped spring).
- Fifteen new examples (angles, inverse angles, unique roots, sway, tables).

## [0.6.0] - 2026-12-04

Every field of engineering in the ANZSRC 2020 classification (229 fields) now has at least one
model. Each of the 24 groups has at least ten models and three certificate kinds. In all: 1460
theorems (522 in 0.5.0) and 103 certificate kinds (25 in 0.5.0). **No independent engineer has
reviewed the new models.**

### Changed
- The folders now follow ANZSRC 2020 instead of OECD FORD. 42 modules moved: change their
  `import` lines. The names inside them are the same, and certificates for 0.5.0 still work.
  - `Englib.Medical.Pharmacokinetics` → `Englib.Biomedical.Pharmacokinetics`
  - `Englib.Cert.Economics.CashFlow` → `Englib.Cert.Finance.CashFlow`
  - `Englib.Cert.Mechanical.Fluid.Pump` → `Englib.Cert.FluidThermal.Fluid.Pump`
  - `Englib.Cert.Mechanical.Thermal.HeatExchanger` → `Englib.Cert.FluidThermal.Heat.HeatExchanger`
  - `Englib.Cert.Mechanical.Nuclear.Containment` → `Englib.Cert.Resources.Nuclear.Containment`
  - `Englib.Cert.Mechanical.Nuclear.CoreCooling` → `Englib.Cert.Resources.Nuclear.CoreCooling`
  - `Englib.Cert.Mechanical.Nuclear.KEff` → `Englib.Cert.Resources.Nuclear.KEff`
  - `Englib.Cert.Mechanical.Nuclear.PressureEquipment` → `Englib.Cert.Resources.Nuclear.PressureEquipment`
  - `Englib.Cert.Mechanical.Nuclear.SteamGenerator` → `Englib.Cert.Resources.Nuclear.SteamGenerator`
  - `Englib.Cert.Mechanical.Nuclear.Validation` → `Englib.Cert.Resources.Nuclear.Validation`
  - `Englib.Cert.Mechanical.Nuclear.WorkerDose` → `Englib.Cert.Resources.Nuclear.WorkerDose`
  - `Englib.Other.Food.ThermalProcessing` → `Englib.Chemical.Food.ThermalProcessing`
  - `Englib.Environmental.Treatment` → `Englib.Chemical.WaterTreatment`
  - `Englib.Electrical.Control.Delay` → `Englib.Control.Delay`
  - `Englib.Electrical.Control.Feedback` → `Englib.Control.Feedback`
  - `Englib.Mechanical.Thermal.HeatCycle` → `Englib.Core.HeatCycle`
  - `Englib.Economics.DiscountedCashFlow` → `Englib.Finance.DiscountedCashFlow`
  - `Englib.Mechanical.Fluid.Pipe` → `Englib.FluidThermal.Fluid.Pipe`
  - `Englib.Mechanical.Fluid.Pump` → `Englib.FluidThermal.Fluid.Pump`
  - `Englib.Mechanical.Thermal.HeatExchanger` → `Englib.FluidThermal.Heat.HeatExchanger`
  - `Englib.Mechanical.Nuclear.Containment` → `Englib.Resources.Nuclear.Containment`
  - `Englib.Mechanical.Nuclear.ContainmentTests` → `Englib.Resources.Nuclear.ContainmentTests`
  - `Englib.Mechanical.Nuclear.CoreCooling` → `Englib.Resources.Nuclear.CoreCooling`
  - `Englib.Mechanical.Nuclear.CoreDesign` → `Englib.Resources.Nuclear.CoreDesign`
  - `Englib.Mechanical.Nuclear.CriticalitySafety` → `Englib.Resources.Nuclear.CriticalitySafety`
  - `Englib.Mechanical.Nuclear.DecayHeat` → `Englib.Resources.Nuclear.DecayHeat`
  - `Englib.Mechanical.Nuclear.DoseLimits` → `Englib.Resources.Nuclear.DoseLimits`
  - `Englib.Mechanical.Nuclear.FuelRod` → `Englib.Resources.Nuclear.FuelRod`
  - `Englib.Mechanical.Nuclear.FuelUse` → `Englib.Resources.Nuclear.FuelUse`
  - `Englib.Mechanical.Nuclear.KEff` → `Englib.Resources.Nuclear.KEff`
  - `Englib.Mechanical.Nuclear.LatticeBenchmarks` → `Englib.Resources.Nuclear.LatticeBenchmarks`
  - `Englib.Mechanical.Nuclear.Multiplication` → `Englib.Resources.Nuclear.Multiplication`
  - `Englib.Mechanical.Nuclear.Plant` → `Englib.Resources.Nuclear.Plant`
  - `Englib.Mechanical.Nuclear.PointKinetics` → `Englib.Resources.Nuclear.PointKinetics`
  - `Englib.Mechanical.Nuclear.PressureEquipment` → `Englib.Resources.Nuclear.PressureEquipment`
  - `Englib.Mechanical.Nuclear.PublishedBenchmarks` → `Englib.Resources.Nuclear.PublishedBenchmarks`
  - `Englib.Mechanical.Nuclear.RodBenchmarks` → `Englib.Resources.Nuclear.RodBenchmarks`
  - `Englib.Mechanical.Nuclear.Shielding` → `Englib.Resources.Nuclear.Shielding`
  - `Englib.Mechanical.Nuclear.SteamGenerator` → `Englib.Resources.Nuclear.SteamGenerator`
  - `Englib.Mechanical.Nuclear.ThermalBenchmarks` → `Englib.Resources.Nuclear.ThermalBenchmarks`
  - `Englib.Mechanical.Nuclear.Validation` → `Englib.Resources.Nuclear.Validation`
  - `Englib.Mechanical.Nuclear.Xenon` → `Englib.Resources.Nuclear.Xenon`

### Added
- Certificate kinds `sprayer` (sprayer application rate), `stall` (stall speed), `sterilization` (sterilization), `deadweight` (deadweight and cargo), `grade` (climbing a grade), `biogas` (biogas energy), `contour` (height by interpolation), `break-even` (break-even quantity), `scaffold` (oxygen in a tissue scaffold), `thermal-shock` (thermal shock), `motion-profile` (trapezoidal move), `divider` (voltage divider tolerance), `recycling` (recycling rate), `risk-reserve` (risk contingency), `landauer` (quantum conductance).
- 17 models so that every group has at least ten: `OtherEngineering.Sprayer`, `Calibration`, `Packing`; `Aerospace.StallSpeed`, `Glide`; `IndustrialBiotech.Recovery`, `Sterilization`; `Maritime.Deadweight`, `Passage`; `Building.Ventilation`, `Egress`; `Automotive.Grade`; `Environmental.Recycling`; `EnvironmentalBiotech.Biogas`; `Geomatic.Scale`; `Practice.Contingency`; `Communications.Nyquist`.
- Certificate kinds `traverse` (traverse closure), `runoff` (runoff coefficient), `compost` (compost C:N ratio), `conveyor` (belt conveyor), `torsion-box` (torsion of a thin-walled box), `pcr` (PCR amplification), `bragg` (Bragg mirror layers).
- 15 models for the thinnest groups: `OtherEngineering.Conveyor`, `Drying`, `Wheatstone`; `Maritime.SlowSteaming`, `Trim`; `Environmental.Runoff`, `Combustion`; `EnvironmentalBiotech.Compost`, `Lagoon`; `Geomatic.Traverse`, `Contour`; `Automotive.Gearing`, `RoadLoad`; `Practice.Estimate`, `Decision`.
- Certificate kinds `following` (following distance), `ramp` (wheelchair ramp), `capacity` (capacity and demand), `draught` (draught in fresh water), `loan` (loan repayment).
- Certificate kinds `weight-balance` (aircraft weight and balance), `hazard` (hazard index), `parcel-area` (parcel area), `ald` (atomic layer deposition), `irrigation` (irrigation), `aeration` (aeration), `remediation` (remediation time).
- 24 more models fill the last empty fields: nanotechnology, biosensors, PCR, lighting, bank capital,
  break-even, ore blending, molecular junctions and more. Every field of the classification now has a model.
- 26 models in empty fields: weight and balance, tyres, stairs, ramps, resilience, OEE, yarn,
  lithography, bioprinting, heart rate and more.
- Certificate kinds `crack` (crack size), `bearing` (bearing life).
- Certificate kinds `fibre` (fibre link budget), `joists` (joist deflection), `reverberation` (room reverberation), `vessel` (thin pressure vessel), `retaining-wall` (retaining wall).
- Certificate kinds `cables` (voltage drop of each circuit), `pv-string` (solar string on the
  coldest day), `erlang` (enough telephone lines) and `clash` (the clash list of a building model is
  exactly right).
- Fifth batch: `FluidThermal.Fluid.Murray`, `Osmosis`, `Venturi`, `VortexShedding`, `LapseRate`,
  `FluidThermal.Numerics.Upwind`, `Chemical.CostScaling`, `CarbonCapture`, `Mixing`,
  `Environmental.EnergyPayback`, `PlanetBalance`, `HazardQuotient`, `Geomatic.Shoelace`, `Helmert`,
  `Materials.Piezo`, `Vegard`, `Nanotechnology.Scherrer`, `Resources.Washing`, `Ellingham`,
  `Building.Clash`, `Finance.Savings`, `Parity`, `CarbonPrice`, `Communications.ErlangB`,
  `Diffusion`, `Aerospace.AirData`, `Stagnation`, `OtherEngineering.Similitude`,
  `EnvironmentalBiotech.Bioremediation`.
- Fourth batch, practical tools in empty fields: `Civil.Materials.ConcreteMix`,
  `Civil.Timber.Joist`, `Building.Reverberation`, `Mechanical.Numerics.Quadrature`,
  `Mechanical.Flywheel`, `Manufacturing.Turning`, `Casting`, `Bezier`,
  `Electrical.Cable.VoltageDrop`, `Electronics.Divider`, `QuantumGates`, `Control.Interlock`,
  `MotionProfile`, `GearRatio`, `DiffDrive`, `Biomedical.StressShielding`, `ScaffoldOxygen`,
  `StrengthDuration`.
- Third batch of everyday models: `Aerospace.Range`, `ThinWall`, `LightTie`;
  `Automotive.FuelUse`, `Following`; `Maritime.Propulsion`, `HullGirder`; `Materials.GrainSize`,
  `Viscoelastic`, `ThermalShock`, `WoodMoisture`; `Geomatic.Photogrammetry`, `Mercator`;
  `Control.PurePursuit`; `Biomedical.Infusion`; `IndustrialBiotech.Aeration`; `Finance.Bond`,
  `Insurance`; `Practice.Margin`, `WaterSupply`; `Communications.FibreLink`, `Window`, `Orbit`,
  `Antenna`; `Electronics.Photodiode`, `SolarCell`, `TestCoverage`.
- More everyday models in empty fields: `Civil.Construction.Earthwork`, `Civil.Fire.SteelHeating`,
  `Civil.Dynamics.Spectrum`, `Civil.Asset.Depreciation`, `Chemical.Combustion`,
  `Chemical.BatteryPack`, `Chemical.PackedBed`, `Chemical.Sludge`, `Chemical.FirstOrder`,
  `Resources.Petroleum.Inflow`, `Resources.Geomechanics.Slope`, `Resources.Mining.Cutoff`,
  `Resources.Electrowinning`, `Environmental.Plume`, `Environmental.Landfill`,
  `FluidThermal.Fluid.Drag`, `FluidThermal.Fluid.PowerLaw`, `FluidThermal.Fluid.Microchannel`,
  `FluidThermal.Heat.Radiation`, `OtherEngineering.Irrigation`.
- Everyday models in empty fields: `Electrical.Circuits.MaxPower`, `Electrical.Power.Photovoltaic`,
  `Electrical.Generation.Hydro`, `Electrical.Electromagnetics`, `Electronics.Matching`,
  `Electronics.Parallel`, `Electronics.Quantizer`, `Electronics.Switching`,
  `Electronics.CurrentLoop`, `Manufacturing.Inventory`, `Manufacturing.Additive`,
  `Manufacturing.Precision`, `Manufacturing.Packaging`, `Mechanical.MEMS`, `Mechanical.Acoustics`,
  `Mechanical.Asset`.
- `Core.Reliability`; `Civil.Geotech.EarthPressure`; `Civil.Hydraulic.OpenChannel`;
  `Electrical.Power.ThreePhase`; `Mechanical.Strength` (plane stress, torsion);
  `Mechanical.Wind.Betz`; `Chemical.Reactor`; `Materials.Fatigue` and `Materials.Fracture`;
  `Economics.Loan`.
- `Mechanical.Fluid.Turbulent`; `Civil.Geotech.Seepage`; `Electrical.Power.Line`.
- `Electrical.Control.Drift`; `Civil.Geotech.Footing`; `Civil.Building.HeatLoss`;
  `Chemical.HotReactor` and `Chemical.Flash`; `Electrical.Power.Storage`.
- `Core.Uncertainty`; `Materials.Elasticity`; `Civil.Concrete`, `Civil.Hydrology`, `Civil.Traffic`;
  `Mechanical.Machine`, `Mechanical.Aerospace`, `Mechanical.Marine`, `Mechanical.Robotics`,
  `Mechanical.Thermal.Refrigeration`; `Electrical.Machines`, `Electrical.Signal`;
  `Environmental.River`; `Other.Industrial`.
- `Core.Calculus`; `Civil.Cable`, `Civil.Plate`, `Civil.Seismic`; `Mechanical.Fluid.Gas`,
  `Mechanical.Thermal.Engine` and `Conduction`; `Electrical.Electronics`; `Medical.Dosing`,
  `BloodFlow` and `Imaging`; `IndustrialBiotech.Growth`; `Other.Industrial.Queue`, `Quality` and
  `Maintenance`.
- `Civil.Geotech.Consolidation`; `Mechanical.Machine.Spring`, `Group` and `Bearing`;
  `Electrical.Power.ACGrid`; `Electrical.Machines.Transformer`; `Electrical.Control.PID` and
  `Kalman`; `Chemical.Equilibrium` and `Distillation`.
- **Finer classification**: ANZSRC 2020 (division, group, field) instead of OECD FORD. Folders are
  groups, and every model has a six-digit field (`docs/classification.json`, with a generated page).
  **Import paths change**; names of theorems and kinds of certificates do not:
  `Mechanical/Nuclear` is now `Resources/Nuclear`; `Mechanical/Fluid` is `FluidThermal/Fluid`;
  `Mechanical/Thermal/{HeatExchanger, Conduction}` are in `FluidThermal/Heat`;
  `Mechanical/Thermal/HeatCycle` is `Core/HeatCycle`; `Mechanical/Robotics` is `Control/Robotics`;
  `Mechanical/Aerospace`, `Mechanical/Marine`, `Electrical/Control`, `Electrical/Electronics` and
  `Civil/Building` are `Aerospace`, `Maritime`, `Control`, `Electronics` and `Building`;
  `Electrical/Signal` is `Communications/Signal`; `Medical` is `Biomedical`;
  `Environmental/Treatment` is `Chemical/WaterTreatment`; `Other/Food` is `Chemical/Food`;
  `Other/Industrial` is `Manufacturing`; `Economics` is `Finance`.
- First models in the empty groups, and 18 new models in total: `Automotive.Braking`,
  `Communications.Radio` and `Routing`, `Geomatic.Position`, `Practice.Risk`,
  `Resources.Mining.Balance`, `Aerospace.Transfer`, `Maritime.Waves`, `Electronics.Converter` and
  `Sensor`, `Materials.Semiconductor` and `Ceramics`, `Mechanical.Machine.Belt`,
  `FluidThermal.Fluid.Settling`, `Manufacturing.Machining`, `Environmental.LifeCycle`,
  `Biomedical.Biomechanics`, `OtherEngineering.Silo`.
- **Water and steam** (`Core.Water`): IAPWS-IF97 regions 1, 2 and 4, with exact rationals.
  Volume and enthalpy are given only with a proof that the point is in its region; which side of
  the saturation line is decided from rationals only. All test values of the release are met
  (`Tests/Water.lean`). Certificate kind `water`.
- **Energy balances with real water values** (`Core.SteamBalance`): boilers and turbines, with
  water states proved in range; the nuclear steam generator gets `steamFlowWater` and
  `SteamGenerator.covers`. Certificate kinds `boiler` and `turbine`.
- **Wet steam** (`Core.WetSteam`): boiling water, dry steam and their mix on the saturation line,
  with exact bounds although the saturation pressure is irrational (a proved Lipschitz bound of the
  formulas). Turbines with a wet outlet (`SteamBalance.WetTurbine`). Certificate kinds `wet-steam`
  and `wet-turbine`.
- **Entropy and the second law** (`Core.SteamEntropy`, `Core.LogBounds`): entropy of water, steam
  and wet steam with exact bounds (the logarithm in the steam formula is bounded by proved
  rationals). The `turbine` and `wet-turbine` checks now also refuse a turbine whose steam would
  lose entropy: such a machine cannot exist.
- Certificate kinds `braking`, `route` and `risk`.
- Second and third models in the thin groups: `Automotive.Electric` and `Cornering`,
  `Geomatic.Levelling` and `Satellite`, `Practice.Tolerance` and `Pareto`, `Nanotechnology.Box`,
  `Cantilever` and `Tunneling`, `Building.EarnedValue` and `Quantities`,
  `OtherEngineering.Instrument`; certificate kind `bill`.
- Certificate kinds `ac-grid`, `spring`, `joint-group`, `pid`, `chemical-equilibrium` and
  `column`.
- Workflow `fresh-install.yml`: installs Englib on a new machine and uses it from another project.
- Certificate kinds `cable`, `storeys`, `logic`, `amplifier`, `queue`, `sampling` and `dosing`.
- Certificate kinds `tolerance`, `concrete-section`, `schedule` and `floating`.
- Certificate kinds `fatigue` and `pipe-loss`, refused outside the tests.
- Certificate kinds `drift`, `footing`, `heat-loss`, `flash` and `storage`.

## [0.5.0] - 2026-12-03

Everyday engineering: beams, frames, pipes, pumps, heat exchangers and electric circuits, with
five more certificate kinds (twenty-five in all), and a beginner's guide. Nothing breaks: files and
Lean code for 0.4.0 still work. **No independent engineer has reviewed the new models.**

### Added
- `Civil.Beam`: bending of beams on two supports or held at one end, bending stress, buckling of
  pinned columns (Euler load), exact check of stress and deflection.
- `Civil.Frame`: plane frames, global balance, strength everywhere in every member.
- `Mechanical.Fluid`: laminar flow in pipes (Hagen-Poiseuille), pipes in series and in parallel,
  pumps (flow, suction, motor).
- `Mechanical.Thermal.HeatExchanger`: parallel and counterflow, logarithmic mean difference, exact
  lower bound of the heat.
- Beginner's guide (`docs/beginners-guide.md`); its code is proved by `lake test`.
- `Electrical.Circuits`: linear circuits in direct and alternating current (one answer only, power
  balance), values in time, switching on and off.
- Certificate kinds `beam`, `frame`, `circuit`, `pump` and `heat-exchanger`; the last
  two are refused outside the tests.

## [0.4.0] - 2026-12-03

Nuclear engineering, compliance with laws and standards by country, proofs that are refused
outside the range of the tests, and eight more certificate kinds (twenty in all). **No nuclear
safety expert has reviewed the nuclear modules or the transcribed rules.**

### Added
- One first module for every second-level field of FORD 2 (Engineering and
  technology) that had none, each with tests:
  - 2.4 `Chemical.Stoichiometry`: element balance, conservation of mass;
  - 2.5 `Materials.Composites`: Voigt and Reuss bounds;
  - 2.6 `Medical.Pharmacokinetics`: accumulation under repeated dosing;
  - 2.7 `Environmental.Treatment`: removal in series, log removal values;
  - 2.8 `EnvironmentalBiotech.Chemostat`: Monod steady state and washout;
  - 2.9 `IndustrialBiotech.EnzymeKinetics`: Michaelis–Menten,
    Lineweaver–Burk, competitive inhibition;
  - 2.10 `Nanotechnology.SizeEffects`: quantum confinement,
    surface-to-volume ratio;
  - 2.11 `Other.Food.ThermalProcessing`: D, z and F values.
- `Core.Saturation`: saturation kinetics shared by 2.8 and 2.9.
- `scripts/check_layers.py` registers all eleven FORD 2 fields.
- `Core.Graph`: the connectivity checker is complete (`connectedFromB_iff`);
  `Reach`, `ConnectedFrom` and `Connected` are decidable.
- `lakefile.toml`: description, keywords, license and homepage for Reservoir.
- `CLAUDE.md`: guide for coding agents.

- `Mechanical.Nuclear`: reactor physics (`KEff`, `PointKinetics`, `FuelRod`,
  `DecayHeat`, `Shielding`), code validation, emergency core cooling criteria by
  country (United States); certificate kind `k-eff-bounds` with a Python producer.
- `Core.Compliance`: `RuleRef.force` (binding, recommendation or standard).
- `Mechanical.Nuclear`: `CoreDesign` (French guide 22), `Xenon`, `FuelUse`,
  `PublishedBenchmarks`.
- Certificate kinds `steam-generator`, `containment`, `nuclear-steel` and `main-circuit`.
- `Mechanical.Nuclear.{RodBenchmarks, ContainmentTests}`: published experiments with their range.
- Core cooling criteria: France (technical guidelines of 2000), with strict limits.
- `Mechanical.Nuclear.LatticeBenchmarks`: 34 published experiments with their range.
- `Mechanical.Nuclear.{SteamGenerator, Containment, PressureEquipment}`.
- `Core.Validity`: validated models need a proof that they are used in range;
  kind `k-eff-validation` refuses anything outside its benchmarks.
- The rest of a nuclear plant: `Mechanical.Nuclear.Plant`, `Mechanical.Thermal.HeatCycle`,
  `Mechanical.Pressure.ThinVessel`, `Core.Redundancy`; kind `core-cooling`.
- `Mechanical.Nuclear.ThermalBenchmarks`: 140 published experiments.
- `Core.Country`: ISO 3166 country codes; `RuleRef.jurisdiction` is now typed.
- `Mechanical.Nuclear`: neutron generations; criticality and worker dose regulations
  as `Rule`s, with the country as data (France so far); new certificate kind
  `worker-dose` with a Python producer.
- `Civil.Steel.EN1993Compression`: Eurocode 3 clauses for members in axial
  compression, as a `Rule`.
- `Core.Compliance`: compliance with laws, regulations and standards, separate
  from claims about models.
- Fortran example producer (`examples/fortran`).
- Buckling laws with a name and a version: `euler` 1, `johnson-parabola` 1.
- Electrical, thermal and chemical dimensions.

### Changed (breaking)
- **The project is now called Englib** (it was EngFacts): the library and namespace are
  `Englib`, the Lake package `englib`, the Python module `englib_cert`, the command
  `englib-check`, the variable `ENGLIB_HOME`, and the repository
  https://github.com/englib-community/Englib. Certificate files do not change.
- `truss-design` certificates must name `strengthLaw` and `bucklingLaw` and give
  `effectiveLengthFactor`, `piSqLower` and each member's `yieldStress`. The
  built-in `9.869` is gone. Python: `design_certificate` takes a `Buckling`.
- `Core.Units`: dimensions come from Physlib (new dependency); `Dim.mul_comm`,
  `Dim.mul_assoc`, `Dim.one_mul` and `Dim.div_self` are now the group lemmas.
- `Thermal.*` and `Treatment.logRemoval_prod`: the base of the logarithm is a
  parameter.

### Removed
- Python build outputs that were committed by mistake.

## [0.3.0] - 2026-12-01

Mechanics, power grids and economics join structures and control; the
library is organised by the OECD fields of research (FORD); EngFacts can now
be used from other software (Python package, GitHub Action).

### Highlights
- **Truss design**: member strength and Euler buckling, proved over `ℝ` from
  exact checks (`truss-design`).
- **Power grids**: DC power flow with line limits and N−1 security for line
  and generator outages with redispatch (`dc-power-flow`).
- **Mechanics**: global 3D equilibrium with tolerances (`static-equilibrium`),
  two-sided natural-frequency bounds (`vibration-frequency`), forced harmonic
  response with amplitude bounds (`forced-vibration`), certified decay rates
  (`vibration-decay`).
- **Economics**: NPV and IRR (`cash-flow`).
- **Implementation effects in control**: bounded disturbances (rounding,
  quantisation) with an explicit ultimate bound, and one-sample computation
  delay.
- **Integration**: `engfacts-cert` Python package and a reusable GitHub
  Action (`uses: engfacts-community/EngFacts@v0.3.0`).
- **Layout**: `Core` (shared foundations) plus one folder per FORD field;
  domains never import each other (`scripts/check_layers.py`).

### Changed
- **New layout, by OECD FORD field** (docs/organization.md). Import paths
  change; declaration names, certificate kinds, JSON and the Python package
  do not:

  | 0.2.0 | 0.3.0 |
  |---|---|
  | `Control.StateSpace`, `Control.Stability` | `Core.Dynamics.StateSpace`, `Core.Dynamics.Stability` |
  | `Control.Lyapunov.{Discrete, Continuous}` | `Core.Dynamics.Lyapunov.{Discrete, Continuous}` |
  | `Control.Feedback` | `Electrical.Control.Feedback` |
  | `Energy.Hydraulic.PipeNetwork` | `Civil.Hydraulic.PipeNetwork` |
  | `Cert.Truss.*`, `Cert.Control.Lyapunov`, `Cert.Energy.PipeNetwork` | `Cert.Civil.Truss.*`, `Cert.Core.Dynamics.Lyapunov`, `Cert.Civil.Hydraulic.PipeNetwork` |

  Modules new in 0.3.0 are listed under their new paths below. `Energy` is
  no longer a folder: energy is a theme across fields (grids in
  `Electrical.Power`, water networks in `Civil.Hydraulic`).
- `quadForm` and the PSD certificates (`PSDCert`, `PSDCert.nonneg`,
  `PSDCert.map_rat`, `quadForm_*` lemmas) moved from `EngFacts.StateSpace`
  (`Control.Stability`, `Control.Lyapunov.Basic` in 0.2.0) to `EngFacts`
  (`Core.QuadForm`), and `hasDerivAt_quadForm` to `Core.QuadForm.Deriv`,
  because Control and Mechanics share them. Code inside `EngFacts.StateSpace`
  is unaffected; external code must drop the `StateSpace.` prefix.

### Added
- `Core.Potential`: potential arguments on any step map: amortised cost
  bound, ranking (iteration) bound, geometric contraction.
- `Core.FlowNetwork`: directed walks (`IsWalk`, decidable) are unit flows;
  potentials telescope along them, and edge costs bounded by potential drops
  bound the cost of every walk (weak duality, as in IPET timing analysis).
- `Core.Dynamics.Lyapunov.Disturbance`: `x[k+1] = A x[k] + w[k]` with bounded `w`
  (rounding, quantisation): input-to-state stability with an explicit
  ultimate bound, from the unchanged Lyapunov certificate of `A`.
- `Electrical.Control.Delay`: sampled-data loop with a one-sample computation
  delay, as a Lyapunov certificate for the augmented matrix.
- `dlti-lyapunov`: optional `disturbance` field; `engfacts-check` reports the
  proved `ultimateBound`. Python: `lyapunov_certificate(..., disturbance=,
  eta=)`, `ultimate_bound`.
- Example `examples/python/digital_controller.py`: a controller with a
  one-sample delay and actuator quantisation.
- `scripts/check_layers.py` (run in CI): registered FORD domains, layering
  `Core` ← domains ← `Cert`, `Cert/` mirroring the source tree.
- `Mechanical.Statics.Wrench`: 3D wrench systems, cross product, transfer of
  moments, `Balanced` within force/moment tolerances, moment balance about
  any point with the propagated tolerance. JSON kind `static-equilibrium`,
  schema, Python `static_equilibrium_certificate` (exact float conversion,
  residuals as tolerances) and `examples/python/equilibrium.py`.
- Two-sided natural-frequency bounds: Rayleigh quotient, `IsRayleighBound`,
  `rayleighBound_le`, `FreqCert.Valid.lam_le_rayleigh`; optional
  `trialVector` in `vibration-frequency` certificates (CLI reports the
  bracket); Python `frequency_certificate(trial_iterations=…)` by exact
  inverse iteration. The identification of the greatest Rayleigh lower bound
  with `ω₁²` (Rayleigh–Ritz) is classical and documented as not formalised.
- `Economics.DiscountedCashFlow`: NPV, continuity, IRR existence in a bracket
  (intermediate value theorem), conventional cash flows (strictly decreasing
  NPV, unique IRR, profitable iff rate < IRR). JSON kind `cash-flow`, schema,
  Python `cash_flow_certificate` (exact NPV, IRR bracket by exact
  bisection) and `examples/python/cash_flow.py`.
- Python producers packaged as `engfacts-cert` (`python/`, pip-installable,
  standard library only); examples, notebook and benchmark import it.
- `action.yml`: the repository is a reusable GitHub Action that checks
  certificates without a local Lean installation (CI job tests it).
- Generator outages with redispatch for DC power flow: `DCGrid.Generator`,
  `redispatch` by participation factors, `sum_redispatch` (lost output exactly
  replaced), `State.ValidFor`, `DCGrid.GenSecure` (power flow, emergency line
  limits, generator capacities after every single generator outage);
  optional `generators` and `generatorContingencies` in `dc-power-flow`
  certificates; Python `redispatch`, `generator_contingencies`.
- `Mechanical.Vibration.Decay`: first-order form `ż = A z` of a damped system
  (`firstOrder`, checked `M⁻¹`), every mechanical solution solves it, and a
  continuous-time Lyapunov certificate gives exponential decay of every
  displacement and velocity at a certified rate. JSON kind `vibration-decay`,
  schema, Python `vibration_decay_certificate` (energy weighting, largest
  certifiable rate by exact bisection: within a few percent of the true
  rate) and `examples/python/vibration_decay.py`, kernel-checked test.
- `ct_lyapunov_certificate` accepts a weighting `Q` and `maximize_alpha`.
- N−1 security for DC power flow: post-contingency states with one line out
  of service (`State.flowWithout`, `State.ValidWithout`), emergency limits,
  `DCGrid.N1Secure`, `slack_balance_of`; optional `emergencyLimits` and
  `contingencies` in `dc-power-flow` certificates (verdict `n-1-secure`);
  Python `n1_contingencies`; the 5-bus example is shown not N−1 secure and a
  reinforced variant certified.
- `Mechanical.Vibration.Forced`: harmonic steady state of
  `M ẍ + C ẋ + K x = F cos(Ω t)` from two linear equations, proved to solve
  the equation of motion over `ℝ`, amplitude bounds `|xᵢ(t)| ≤ Aᵢ`, and
  `IsForcedSolution.sub` (deviations are free vibrations). JSON kind
  `forced-vibration`, schema, Python `forced_vibration_certificate` and
  `examples/python/forced_vibration.py` (machine foundation at 1500 rpm
  certified, at 300 rpm near resonance rejected), kernel-checked test.
- `Electrical.Power.DCPowerFlow`: transmission grids in the DC approximation;
  exact power flow solutions and line limits, slack balance,
  `Σ θ P = Σ f²/b ≥ 0`. JSON kind `dc-power-flow`, schema, Python producer
  (exact solve) and `examples/python/dc_power_flow.py` (5-bus grid, peak
  overload rejected), kernel-checked test.
- First Mechanics module, `Mechanical.Vibration.Linear`: the energy of
  `M ẍ + C ẋ + K x = 0` never increases with dissipative damping and is
  conserved without; natural-frequency certificates `ω² ≥ λ` from an exact
  `LDLᵀ` of `K − λ M` (Rayleigh bound), transported to `ℝ`. JSON kind
  `vibration-frequency`, schema, Python producer (bisection with exact
  factorisations, no eigenvalue solver) and `examples/python/vibration.py`
  (shear frame, machine foundation), kernel-checked test.
- `Civil.Truss.Strength`: member strength `|N| ≤ A σ_allow` and Euler
  buckling `|N| ≤ π² E I / (γ L²)` checks, decided exactly over `ℚ`
  (without square roots, with the rational bound `9.869 ≤ π²`) and proved
  over `ℝ`; `TrussSolution.DesignOK`. `Core.Units`: `secondMoment`,
  `euler_load`, `stress_mul_area`.
- JSON kind `truss-design` (`Cert.Civil.Truss.Design`): equilibrium plus member
  checks; schema, CLI verdict, Python `design_certificate` and
  `examples/python/truss_design.py` (steel Warren truss), corpus,
  kernel-checked test.

## [0.2.0] - 2026-12-01

First public release. Four disciplines, five certificate kinds, a website
with the API reference of every module, and producers in four languages.

### Highlights
- **Structural statics of trusses**: virtual work, Maxwell's rule proved
  necessary, stability/mechanism certificates with completeness (Fredholm
  alternative), static determinacy, and assembly-sequence (Henneberg type I)
  certificates that scale linearly.
- **Exact Lyapunov certificates** in discrete and continuous time, checked
  over `ℚ`; the continuous-time results hold for every real solution.
- **First Energy module**: flow networks with Tellegen's theorem, and water
  distribution networks certified with exact continuity and an explicit
  energy tolerance.
- **Organised and documented like Mathlib**, with a website:
  https://engfacts-community.github.io/EngFacts/.

### Added
- Civil (`EngFacts/Civil/Truss/`):
  - `Statics`: equilibrium matrix `A` and statics matrix `[A | E]`, principle
    of virtual work, Maxwell's rule necessary over any field, mechanism
    detection when the count fails.
  - `Determinacy`: right-inverse (stability) and mechanism certificates,
    mutually exclusive and, over a field, complete
    (`loadCarrying_iff_no_mechanism`, `exists_rightInverse_iff`);
    `determinate_iff` (carries every load ∧ `m + r = d n`).
  - `Assembly`: assembly sequences from the ground or relative to a rigid
    base (`Mesh.RigidBase`), proving that no mechanism exists.
- Control (`EngFacts/Control/Lyapunov/`):
  - `Basic`: exact positive-semidefiniteness certificates (`LDLᵀ`), transfer
    from `ℚ` to any ordered field.
  - `Discrete`: `x[k+1] = A x[k]`; exponential decay, transient bounds,
    convergence to 0.
  - `Continuous`: `ẋ = A x`; `V(x(t)) ≤ e^{−2α(t−s)} V(x(s))`, transient
    bounds and convergence for every real solution.
- Networks and energy:
  - `Core.FlowNetwork`: continuity on graphs, global balance, Tellegen's
    theorem (any commutative ring).
  - `Energy.Hydraulic.PipeNetwork`: reservoirs, demands, head loss
    `r Q |Q|`; mass balance, power balance, dissipation bound, certified
    flow direction for states with an explicit energy tolerance.
- Certificates (`EngFacts/Cert/`): kinds `truss-stability` (right inverse,
  mechanism, or assembly sequence with optional rigid base), `dlti-lyapunov`,
  `ctlti-lyapunov` and `pipe-network`, with JSON schemas, CLI verdicts,
  specific diagnostics and corpus files; sparse stability checking
  (`Cert.mul_eq_sum_support`); unknown kinds are rejected.
- Producers: Python (`stability_certificate`, `assembly_certificate`,
  `lyapunov_certificate`, `ct_lyapunov_certificate`,
  `pipe_network_certificate` and example scripts); C++, Java and Rust produce
  equilibrium, stability (inverse and assembly) and discrete-time Lyapunov
  certificates, content-identical to Python.
- Tooling: axiom audit of every declaration (`scripts/CheckAxioms.lean`),
  Batteries linters (`scripts/Lint.lean`) and Mathlib style linters on every
  build, generated import file (`scripts/mk_all.py`), module statistics
  (`scripts/module_stats.py`), CI-equivalent script (`scripts/ci_local.sh`),
  benchmarks (`scripts/benchmark.py`, weekly workflow).
- Website on GitHub Pages: homepage from the README and guides
  (`scripts/build_site.py`) and the doc-gen4 API reference (`Docs` workflow).
- Docs: `docs/organization.md` (layout, planned Mechanics and Energy folders,
  module conventions), `docs/state-of-the-art.md`, `docs/references.bib`;
  every module docstring follows Mathlib's structure. Paper updated.
- Community: `SECURITY.md` (private reporting of soundness issues),
  `CODEOWNERS`, updated PR template, starter issues.

### Changed
- Library reorganised by discipline: truss modules in
  `EngFacts/Civil/Truss/`, checkers in `EngFacts/Cert/{Truss,Control,Energy}/`,
  shared JSON helpers in `EngFacts/Cert/Basic`. Declaration names are
  unchanged; **import paths changed**.
- Lake package renamed `engfacts` (library and namespace stay `EngFacts`).
- Repository moved to https://github.com/engfacts-community/EngFacts.
- Copyright of the existing code: Alter Ego Engineering; contributors keep
  theirs (no CLA, Developer Certificate of Origin sign-off). Affiliation in
  `CITATION.cff` and the paper.

### Fixed
- Docs: the Java example needs Java 17+ (records), not 11.

## [0.1.0] - 2026-11-30 (internal milestone, not tagged)

### Added
- `Core`: type-level dimensions (`Dim`, `Quantity`), positivity refinements,
  finite graphs with a sound connectivity checker.
- `Control`: LTI state-space systems, superposition and free/forced
  decomposition, invariant sets, Lyapunov and ranking-function lemmas,
  quadratic Lyapunov test, series/parallel/output-feedback realisations.
- `Civil`: non-degenerate meshes, supports and boundary conditions,
  force-density equilibrium with global force and 2D moment balance.
- `Cert`: JSON truss certificate format, proof-carrying `VerifiedTruss`,
  `scripts/engfacts-check` CLI with `--json` output.
- Examples in Python (incl. Jupyter notebook), C++, Java and Rust.
- Documentation, disclaimer, citation metadata and paper draft.

[Unreleased]: https://github.com/englib-community/Englib/compare/v0.9.5...HEAD
[0.9.5]: https://github.com/englib-community/Englib/compare/v0.9.4...v0.9.5
[0.9.4]: https://github.com/englib-community/Englib/compare/v0.9.3...v0.9.4
[0.9.3]: https://github.com/englib-community/Englib/compare/v0.9.2...v0.9.3
[0.9.2]: https://github.com/englib-community/Englib/compare/v0.9.1...v0.9.2
[0.9.1]: https://github.com/englib-community/Englib/compare/v0.9.0...v0.9.1
[0.9.0]: https://github.com/englib-community/Englib/compare/v0.8.0...v0.9.0
[0.8.0]: https://github.com/englib-community/Englib/compare/v0.7.0...v0.8.0
[0.7.0]: https://github.com/englib-community/Englib/compare/v0.6.0...v0.7.0
[0.6.0]: https://github.com/englib-community/Englib/compare/v0.5.0...v0.6.0
[0.5.0]: https://github.com/englib-community/Englib/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/englib-community/Englib/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/englib-community/Englib/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/englib-community/Englib/releases/tag/v0.2.0
