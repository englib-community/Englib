# Certificate formats

A **certificate** is a JSON file with a claim, and the numbers that show why it is true. Your program writes it, in any
language. The checker, `englib-check`, reads it and calculates again.

This page is for people who write such files, or programs that write them. It has the rules for all certificates. Each
**kind** of certificate has a page of its own, with its fields, its meaning and its limits: see [the kinds](#the-kinds).

[A small example](#a-small-example) · [Numbers](#numbers) · [Arrays in files](#arrays-in-files) ·
[Advice](#advice-margins-sensitivity-and-fixes) · [Bad news](#bad-news) · [The report](#the-report) ·
[Schemas](#schemas) · [Versioning](#versioning) · [The kinds](#the-kinds)

**You work in Python?** Then you rarely write these files yourself: see [daily usage](daily-usage.md).

## A small example

A person works 4 hours at 90 dBA, and 5/3 hours at 94.5 dBA. Does the day respect the noise limit of the United States?

![The parts of a certificate: the kind, the rule, and the numbers](figures/certificate.svg)

```bash
englib-check day.json
```

```text
OK   day.json  (dose 0.916666; evidence still needed: [the levels measured as the regulation requires (A-weighting, slow response), impulsive noise and the hearing conservation programme are other duties])
```

The field `kind` says which check to use. The other fields belong to this kind, and its page describes them
([`noise-dose`](kinds/noise-dose.md)). The answer also says what the checker cannot know.

| Exit status of `englib-check` | Meaning |
|---|---|
| 0 | every certificate is proved |
| 1 | at least one was refused; with `--strict` (since release 0.9.5), also if one proves [bad news](#bad-news) |
| 2 | a wrong command, or a file that cannot be read |

For a program, `--json` gives one JSON line for each certificate, and `--report` adds a [record](#the-report). The
[examples](../examples/README.md) have a small helper for each language that writes and checks certificates.

## Numbers

Wherever a certificate gives an exact fraction (`rat` in the schemas), it may be
written in any of three forms, read alike:

- a JSON number, such as `0.1`, `-2.5e3` or `7`: its exact decimal value as written (`0.1` is
  1/10). Nothing is rounded, and a floating-point number written by a program is read as the
  decimal it wrote (Python, for instance, writes the shortest decimal that gives back the same
  double). At most 100000 decimal places;
- a string `"n/d"` or `"n"`, such as `"3/4"` or `"-7"`, for fractions that have no finite
  decimal form;
- an object `{"num": n, "den": d}`, the original form: **deprecated**. It is still read, and
  will stay readable, so that certificates written before stay checkable; new certificates
  use the two forms above (the schemas mark it `deprecated`).

Integers may be arbitrarily large, and fractions need not be in lowest terms.

Every theorem is about these exact values: a certificate from a program that computes in
floating point says what it wrote, and a check of an equality (equilibrium, a residual) needs
numbers that satisfy it exactly. Where they cannot, a kind can prove a bound on the error
instead, as `linear-system` and `sparse-system` do for the answer of a linear solver. The Python
package reads every form (`read_fraction`) and writes the short ones (`fraction_text`; `compact`
turns a certificate written with objects into the short forms).

## Values that nothing real can have

A formula gives a number also for a negative mass, and a claim about every part of an empty list is
true. The checker refuses such certificates where they would otherwise pass, because their theorem
would say nothing useful: a negative amount (a length, a mass, a time), a share outside 0 to 1 (an
efficiency of 90% is written `0.9`), a range with its high end first, a model with no part. The page
of each kind says what it refuses. A value that is possible but wrong is not noticed: a wrong unit is
still a wrong claim.

## Arrays in files

Wherever a certificate gives an array of numbers, it may give instead a reference to a file
beside it (`arrayFile` in `common.schema.json`):

```json
"weights": {"file": "arrays/w0.npy", "sha256": "c6b32c1c…"}
```

- The file is a NumPy `.npy` file (versions 1 to 3, little- or big-endian, C or Fortran order),
  or raw little-endian data with `"dtype"` and `"shape"` given in the reference.
- Element types: `float16`, `float32`, `float64`; `bfloat16`, `float8_e5m2` and
  `float8_e4m3fn`, named as in the Python package `ml_dtypes`, the 8-bit ones from the OCP 8-bit
  Floating Point Specification (OFP8), Revision 1.0; and the integers `int8` to `int64`, `uint8`
  to `uint64`. `ml_dtypes` saves its types in NumPy files as raw bytes (a void type), so the
  reference must then give `"dtype"`.
- Floating-point values are read exactly, as the binary interchange formats of IEEE 754-2019,
  clause 3.4, define them (`Englib.Float.Binary.decode`). A value of `float32` is the fraction
  it stands for, not a decimal near it. Infinities and NaNs are refused.
- A model (`.onnx`) or a property (`.vnnlib`) needs neither `"dtype"` nor `"shape"`: the reference
  stands for the list of the file's bytes, and the kinds that take such files
  ([`onnx-vnnlib-proof`](kinds/onnx-vnnlib-proof.md)) decode them.
- The path is relative to the certificate's folder, without `..`. The checker refuses the file
  unless its SHA-256 is the one given, then checks the certificate as if the array had been
  written in place of the reference. The meaning of every kind is unchanged, and the schemas
  describe the certificate after this replacement.
- The SHA-256 in the report (`--report`) is that of the certificate's text. That text holds the
  hash of every file it refers to, so the report binds the files too.

Such files are smaller and quicker to write than decimal text, and nothing is lost in a
conversion to decimals. A 1000 × 1000 matrix of `float32` takes 4 MB as a `.npy` file, against
20 MB as exact fractions in JSON. The checker never turns the array into text: it keeps the
file's bytes, looks at each element once to refuse infinities and NaNs, and decodes each one
when the kind reads it, straight into the exact number the kind keeps. Most kinds read the
arrays so; a few read the certificate's text, and for those the arrays are written out as JSON
text first.

In Python, `array_file(folder, name, values, dtype)` writes a `.npy` file (NumPy is not needed)
and returns the reference; `check(..., base=folder)` checks certificates given as dicts whose
files are in `folder`, and `resolve` reads the arrays as the checker does. For any kind,
`with_array_files(cert, folder)` moves every array of at least 1000 numbers to a file, when a
binary file holds its numbers exactly (integers; fractions that are exactly binary64 numbers, as
a solver's doubles are); other arrays, such as decimals like `0.1` (read as 1/10), stay in the
certificate.

The helpers of the other languages write `.npy` files too, for `float64` and `int64` arrays of
one or two dimensions, and return the reference: `array_file` and `int_array_file` in C++
(`englib.hpp`) and Rust, `arrayFile` in Java and TypeScript, the generic `array_file` in Fortran
(`englib.f90`); each also has `check_files` (`checkFiles`) to check certificates already written
to a folder, so that their files are found. `examples/*/noise_dose` writes and checks one
certificate with its arrays in files in each language.

The schemas of the kinds describe the certificate after the replacement: validate a certificate
with file references after `resolve`, or against `common.schema.json#/$defs/arrayFile` where it
refers to a file.

## Range of validity

A formula that uses measured numbers (a friction, a coefficient of a correlation) holds where
they were measured. A certificate of such a kind may carry a `validity` block: the tests, and the
fields of the certificate that they cover.

```json
"validity": {"fields": ["speed", "slowing", "reaction"],
             "tests": [{"speed": 8, "slowing": 4, "reaction": 1},
                       {"speed": 25, "slowing": 6, "reaction": 2}]}
```

The range is computed from the tests (the lowest and the highest value of each field), and the
checker refuses the certificate if a field of it lies outside, or if the block leaves out one of
the fields that the kind needs. `--require-range` also refuses a certificate without a block.
The JSON line of an accepted certificate has `"validity": "in-range"` or `"none"`. The
[page on validation](validation.md) says which kinds have such a range and which only check
arithmetic. Python: `with_validity`.

## Advice: margins, sensitivity and fixes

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

## Bad news

*Since release 0.9.5. Older releases write `OK` for these certificates too.*

A certificate can be right and prove that something is wrong, or that the question is not decided: a
structure that can move (`mechanism`), a change in the data of a model in service (`ALARM`). The checker
accepts it, since what it claims is proved, and says that it is bad news:

* the text line starts with `WARN`, not `OK`, and gives the reason;
* the JSON line has `"ok": true` and the field `badNews`, the reason in a few words. Without bad news
  there is no such field;
* the exit status stays 0, and a last line on standard error counts these certificates. With
  `--strict` the exit status is 1: use it in scripts and tests.

[`verdicts.json`](verdicts.json) classes every verdict of the checker. Four kinds have a verdict that is bad
news in some cases only, and set `badNews` then: `design-of-experiments` when an effect of the model cannot
be estimated, `covering-array` when a combination that can occur is in no test, `cash-flow` when the net
present value is negative, and `single-points` when there is a single point of failure. A `requirements` or
`assurance-case` certificate whose evidence passes and is bad news has `badNews` too. The GitHub Action
fails on bad news unless its input `fail-on-bad-news` is `false`.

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
| `customBuild` | only in a [custom build](custom-checker.md): the certificate kinds that build has |

The digest identifies the file; it is not part of any proof. `verifier` and `guarantee` come from
a table generated by `scripts/schemas.py` (`Englib/Cert/Fields.lean`), and `Tests/CheckerReport.lean`
checks that each function exists and returns that type.

## Schemas

Every kind has a JSON Schema, published on the website at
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

## Versioning

Breaking changes to the formats will bump the minor version (pre-1.0) and add
a `"format"` field; current certificates have none. Equilibrium certificates
written for v0.1 (no `kind` field) remain valid.

## The kinds

<!-- kinds:begin -->

The 516 kinds, by the field of the module that checks them. Each page gives the fields of the certificate, what the checker proves, and its error messages.

### Shared foundations

| `kind` | Claim | Page |
|---|---|---|
| `"area-metric"` | the area between the distributions of a model's predictions and of measured data is at most a required value | [Validation: area metric](kinds/area-metric.md) |
| `"bar-error"` | a finite element solution on a bar is within a bound of every exact solution, at every point | [Bar-error certificates](kinds/bar-error.md) |
| `"barrier"` | a polynomial system that starts in given sets never enters given unsafe sets | [Barrier certificates](kinds/barrier.md) |
| `"boiler"` | a heat power turns a steam flow of feed water into steam (IAPWS-IF97 values) | [Boiler and turbine certificates](kinds/boiler.md) |
| `"brick-error"` | the energy of the error of an approximate 3D solution is at most `tol²` | [Brick-error certificates](kinds/brick-error.md) |
| `"buckling"` | a structure is stable for every load factor up to a given value | [Buckling certificates](kinds/buckling.md) |
| `"capacity-design"` | every protected part holds whatever the fuses carry up to their overstrength, so the fuses give way first | [Capacity design certificates](kinds/capacity-design.md) |
| `"cfg-ambiguous"` | a string of tokens has two parse trees in a context-free grammar | [Context-free grammar: ambiguous](kinds/cfg-ambiguous.md) |
| `"cfg-ll1"` | a context-free grammar over tokens is LL(1), so every string has at most one parse tree | [Context-free grammar: LL(1), hence unambiguous](kinds/cfg-ll1.md) |
| `"cfg-lr1"` | a context-free grammar over tokens has an LR(1) automaton without conflicts, so every string has at most one parse tree | [Context-free grammar: LR(1), hence unambiguous](kinds/cfg-lr1.md) |
| `"cfg-useful"` | every production of a context-free grammar is used in some derivation of a string of tokens from the start symbol | [Context-free grammar: every production is useful](kinds/cfg-useful.md) |
| `"cohort-convergence"` | on the chosen mesh, the discretization error of every case of a cohort, against its finest mesh, is at most a bound | [Solution verification over a cohort: the mesh is fine enough for every case](kinds/cohort-convergence.md) |
| `"combinations"` | a linear structure holds under every combination of its actions | [Load combination certificates](kinds/combinations.md) |
| `"cone-program"` | a linear, second-order cone or semidefinite program: bounds on the optimum, or no feasible point | [Bounds of cone programs (linear, second-order cone, semidefinite)](kinds/cone-program.md) |
| `"conformal-alarm"` | an input like the calibration ones raises an alarm with probability at most `α`, within each group, and the inputs that raise one are those listed | [An alarm for unusual inputs, with a proved rate of false alarms](kinds/conformal-alarm.md) |
| `"conformal-coverage"` | a threshold on a model's scores, calibrated on `n` items, gives prediction sets that hold the true answer with probability at least `1 − α` for exchangeable data | [Conformal coverage certificates](kinds/conformal-coverage.md) |
| `"conformal-groups"` | thresholds calibrated in each group of items give prediction sets that hold the true answer with probability at least `1 − α` within each class or operating region | [Prediction sets with a promise for each class or operating region](kinds/conformal-groups.md) |
| `"conformal-risk-control"` | with the chosen value of a parameter, the expected loss of a new item is at most `α`, for losses that never grow with the parameter | [A parameter that keeps an expected loss within a bound](kinds/conformal-risk-control.md) |
| `"conformal-shift-monitor"` | from the scores of a model in service, whether an alarm for a change is due and at which item, by a rule that ever raises a false alarm with probability at most `risk` | [An alarm for a change in the data of a model in service](kinds/conformal-shift-monitor.md) |
| `"controllability"` | the inputs can steer every state; the sensors can see every state | [Controllability certificates](kinds/controllability.md) |
| `"covering-array"` | every combination of levels of any `strength` factors is in at least one test, or is impossible because of the forbidden combinations | [Tests that hold every combination of a few options](kinds/covering-array.md) |
| `"ctlti-lyapunov"` | `ẋ = A x` is exponentially stable | [Continuous-time Lyapunov certificates](kinds/ctlti-lyapunov.md) |
| `"demand-failure-probability"` | a safety function of redundant channels, proof-tested at intervals, is on average down with at most, or more than, a stated probability | [Demand failure probability certificates](kinds/demand-failure-probability.md) |
| `"design-code"` | demand at most capacity in every check of a cited law or standard, for every input in range (the copy of the rule needs review) | [Design-code certificates](kinds/design-code.md) |
| `"design-of-experiments"` | which effects of a linear model a plan of tests can estimate, with what variance, and which neglected interactions are confused with each | [What a plan of tests can estimate, and what it confuses](kinds/design-of-experiments.md) |
| `"dlti-dwell-time"` | `x[k+1] = A_{s(k)} x[k]` is stable when switches are at least `τ` steps apart | [Dwell-time certificates](kinds/dlti-dwell-time.md) |
| `"dlti-lyapunov"` | `x[k+1] = A x[k]` is exponentially stable | [Discrete-time Lyapunov certificates](kinds/dlti-lyapunov.md) |
| `"dlti-switched-lyapunov"` | `x[k+1] = A_{s(k)} x[k]` is stable for every switching sequence | [Switched-system certificates](kinds/dlti-switched-lyapunov.md) |
| `"dt-sos-lyapunov"` | a polynomial map `x[k+1] = f(x[k])` is stable, globally or in a region | [Sum-of-squares certificates for polynomial maps in discrete time](kinds/dt-sos-lyapunov.md) |
| `"elastic-brick-error"` | the energy of the error of an approximate displacement of a 3D elastic solid made of bricks is at most `tol²` | [Elastic-brick-error certificates](kinds/elastic-brick-error.md) |
| `"elastic-tet-error"` | the energy of the error of a finite element solution of 3D elasticity on tetrahedra is at most `tol²` | [Elastic-tet-error certificates](kinds/elastic-tet-error.md) |
| `"elastic-tri-error"` | the energy of the error of an approximate displacement of a plane elastic body on a mesh of triangles is at most `tol²` | [Elastic-tri-error certificates](kinds/elastic-tri-error.md) |
| `"equations"` | a system of equations has exactly one solution in a box, for every value of its parameters | [Equations certificates](kinds/equations.md) |
| `"error-accumulation"` | an error carried from step to step of a repeated computation, amplified by at most `L` and increased by at most `δ` at each step, stays within a bound | [Error accumulation certificates](kinds/error-accumulation.md) |
| `"error-rate-bound"` | a test set with `k` errors in `n` items shows, at confidence `1 − α`, that a model's error rate is at most a bound | [Error rate bound certificates](kinds/error-rate-bound.md) |
| `"exceedance-probability"` | a formula passes a limit with at most a stated probability, from inputs known as ranges with probabilities, independent or not | [Exceedance probability certificates](kinds/exceedance-probability.md) |
| `"explicit-step"` | a time step is stable for the central difference scheme with lumped masses | [Explicit time step certificates](kinds/explicit-step.md) |
| `"failure-probability-bound"` | `n` independent trials with `k` failures show, at confidence `1 − α`, that the failure probability is at most a bound | [Failure probability bound certificates](kinds/failure-probability-bound.md) |
| `"failure-rate-bound"` | `k` failures in an exposure `T` show, at confidence `1 − α`, that a constant failure rate is at most a bound (a lower bound on the MTBF) | [Failure rate bound certificates](kinds/failure-rate-bound.md) |
| `"fault-tree"` | the probability of a system failure is at most a limit, from ranges for its basic events | [Fault-tree certificates](kinds/fault-tree.md) |
| `"few-tests-validation"` | a quantity, or the error of a model, stays within given bounds at every point of a box of inputs, from a few tests and assumed trends or greatest slopes | [A bound over the whole domain of use from a few tests](kinds/few-tests-validation.md) |
| `"float-error-bound"` | every run of a sum, a dot product, Horner's rule, a triangular solve, a solve by LU or L D Lᵀ factorization or by Cholesky's method, a linear recurrence (a loop, a filter, a feedback loop) or a formula (`+ − × ÷ √`, fused multiply-add) on given inputs, in an IEEE 754 binary format, is within a bound of the exact result | [Floating-point error bound certificates](kinds/float-error-bound.md) |
| `"flow-network-balance"` | the design flows of a P&ID or duct diagram balance at every part | [Flow-network-balance certificates](kinds/flow-network-balance.md) |
| `"formula-cases"` | a design rule written as a table of cases has no gap and no overlap; each formula is defined on its region, within limits, monotone, and the cases meet without a jump | [Formula case table certificates](kinds/formula-cases.md) |
| `"frequency-bands"` | every natural frequency of a structure is above a limit and outside given bands | [Frequency-bands certificates](kinds/frequency-bands.md) |
| `"gas-heating"` | a flow of an ideal gas mixture warmed or cooled at constant pressure takes a given heat (and has a given entropy change), within a tolerance | [Gas heating certificates](kinds/gas-heating.md) |
| `"grid-convergence"` | a claimed numerical uncertainty is at least the grid convergence index, with the rule `gci-v1` | [Solution verification: grid convergence index](kinds/grid-convergence.md) |
| `"hypothesis-test"` | each supposition about an object is rejected by the measures, or consistent with them, with the departure above which a rejection is certain, or that none can show | [Hypothesis test certificates](kinds/hypothesis-test.md) |
| `"integer-cases"` | a table of cases over integer variables has exactly one case at every point of its domain | [Integer case tables: no gap, no overlap](kinds/integer-cases.md) |
| `"integer-ranges"` | an integer computation, or a loop, keeps every value within its type (or a range claimed), for every input within its range | [Integer ranges: no overflow, for every input](kinds/integer-ranges.md) |
| `"least-squares"` | the weighted least-squares values of redundant linear measures are within a tolerance of those given, with the variances of derived quantities and the size of the residuals | [Least-squares adjustment certificates](kinds/least-squares.md) |
| `"linear-range"` | what limits on linear expressions force on other expressions, and the smallest mistake in one limit that is certain to show | [Linear range certificates](kinds/linear-range.md) |
| `"linear-system"` | the floating-point answer of a linear model is close to the exact one, and within limits | [Linear system certificates](kinds/linear-system.md) |
| `"lp-optimal"` | a plan is the cheapest within a gap, among all plans that meet the constraints | [Optimal plan certificates](kinds/lp-optimal.md) |
| `"manufactured-solution"` | the source term given to a code is the differential operator applied to the manufactured solution, `L u = f` at every point; optionally, the boundary data are those of `u`, and the code's errors against `u` show its formal order | [Code verification: a manufactured solution with its source term proved](kinds/manufactured-solution.md) |
| `"mealy-equivalence"` | two Mealy machines give the same outputs on every sequence of inputs (`equivalent`), or the right one does on every sequence the left one allows (`conforms`) | [Mealy machines: equivalent, or conforming](kinds/mealy-equivalence.md) |
| `"measurement-uncertainty"` | the combined standard uncertainty of a measurement result is at most the one claimed, from the standard uncertainties of its inputs | [Measurement uncertainty certificates](kinds/measurement-uncertainty.md) |
| `"mesh-quality"` | no element of a mesh is inverted, and its angles and edges are within the claimed bounds | [Mesh quality certificates](kinds/mesh-quality.md) |
| `"minimal-conflict"` | named sets of limits that cannot all hold, none of which has a member to spare, and limits to drop so that the others do | [Minimal conflict certificates](kinds/minimal-conflict.md) |
| `"modal-combination"` | the SRSS or CQC combination of modal peaks lies between claimed bounds (each correlation bracketed exactly) | [Modal combination certificates](kinds/modal-combination.md) |
| `"mode-frequencies"` | each natural frequency, by its number, lies in a given range; a computed mode shape matches the true one (MAC) | [Mode-frequencies certificates](kinds/mode-frequencies.md) |
| `"mode-residuals"` | each claimed range holds a natural frequency of a model with lumped masses, proved from a computed mode shape and its residual | [Mode-residuals certificates](kinds/mode-residuals.md) |
| `"nasa-credibility"` | every factor of a NASA-STD-7009B capability or results assessment reaches the threshold set by the project | [Credibility of models and simulations: NASA-STD-7009B assessment levels](kinds/nasa-credibility.md) |
| `"net-graph-bounds"` | every input in a box gives outputs of a network graph within the claimed bounds | [Network graphs (convolutions, residual connections, pooling): output bounds over a box](kinds/net-graph-bounds.md) |
| `"net-graph-deployed"` | every input in a box gives outputs `y` of a network graph, **as run** in floating point, with `objective · y ≤ bound` (and each further claim; or at least one of several claims) | [Network graphs (convolutions, residual connections, pooling): a property of the network as deployed](kinds/net-graph-deployed.md) |
| `"net-graph-float-bounds"` | every input in a box gives outputs of a network graph, run in a floating-point format, within the claimed bounds | [Network graphs run in floating point: output bounds over a box](kinds/net-graph-float-bounds.md) |
| `"net-graph-proof"` | every input in a box gives an output `y` of a network graph with `objective · y ≤ bound` (and each further claim; or at least one of several claims), proved by case splits and backward linear bounds | [Network graphs (convolutions, residual connections, pooling): a property proved by case splits](kinds/net-graph-proof.md) |
| `"net-graph-slopes"` | over a box of inputs, outputs of a network graph grow or fall with given inputs, and change by at most claimed Lipschitz bounds | [Network graphs: monotonicity and Lipschitz bounds over a box](kinds/net-graph-slopes.md) |
| `"nonlinear-tet-error"` | the error of a finite element solution in a solid whose conductivity depends on the temperature is at most `tol²`, and an average temperature lies in `[lo, hi]` | [Nonlinear-tet-error certificates](kinds/nonlinear-tet-error.md) |
| `"nonlinear-tri-error"` | the error of a finite element solution with a material that saturates is at most `tol²`, and the energy of the field lies in `[lo, hi]` | [Nonlinear-tri-error certificates](kinds/nonlinear-tri-error.md) |
| `"normalized-equation"` | the equation holds exactly when its normalized form does, and every normalized coefficient is a number times a dimensionless group of the references | [Normalized equations: the same equation in dimensionless form](kinds/normalized-equation.md) |
| `"onnx-vnnlib-proof"` | no input of the networks in some ONNX files, with the values they give, meets all the assertions of a VNN-LIB file (the query is `unsat`) | [Networks in ONNX files: a VNN-LIB query](kinds/onnx-vnnlib-proof.md) |
| `"optimal-design"` | no plan of tests on a domain is better than this one, for a stated linear model, by more than a given efficiency | [How far a plan of tests is from the best one](kinds/optimal-design.md) |
| `"order-of-accuracy"` | on the two finest meshes, the observed order of accuracy is within a tolerance of the formal order | [Code verification: observed order of accuracy](kinds/order-of-accuracy.md) |
| `"paired-comparison"` | simulated and measured values at the same sites differ by an RMS error of at most `maxRms`, and their Pearson correlation is at least `minCorrelation` | [Validation: RMS error and correlation of paired values](kinds/paired-comparison.md) |
| `"pcmm"` | every element of a simulation effort is assessed at or above the maturity its project requires | [Simulation maturity: predictive capability maturity model](kinds/pcmm.md) |
| `"pi-groups"` | the groups are dimensionless, independent and complete: any relation between the quantities that does not depend on the units is a relation between the groups; given values put each bounded group in its range | [Dimensionless groups: a complete set (Buckingham's Π theorem)](kinds/pi-groups.md) |
| `"plane-collapse"` | a plane body of a rigid, perfectly plastic material carries its loads at a factor `lo`, and no stress field carries them above `hi` | [Plane-collapse certificates](kinds/plane-collapse.md) |
| `"plastic-collapse"` | a ductile structure carries a required load factor, with its collapse factor bracketed | [Plastic collapse certificates](kinds/plastic-collapse.md) |
| `"plate-error"` | the energy of the error of a finite element solution on a rectangular plate is at most `tol²` | [Plate-error certificates](kinds/plate-error.md) |
| `"polygon-section"` | the exact area, centroid and second moments (and section moduli) of a cross-section bounded by polygons, with holes; the rings are simple, apart, and the holes inside | [Cross-section certificates](kinds/polygon-section.md) |
| `"potential-network"` | the potentials and flows of a network (electric, thermal, groundwater) found by a solver are within limits | [Potential network certificates](kinds/potential-network.md) |
| `"prediction"` | a real quantity predicted by a simulation is within its limits for all inputs in their ranges, with the numerical error, the inputs and the error of the model all counted | [Prediction certificates](kinds/prediction.md) |
| `"quantized-graph-proof"` | every integer input in a box gives integer outputs `y` of an int8 network graph, under the requantisation rule of a named runtime, with `objective · y ≤ bound` (and each further claim), and no 32-bit accumulator overflows | [Integer networks with convolutions: a property proved for the integers that the device runs](kinds/quantized-graph-proof.md) |
| `"quantized-net-bounds"` | every input in a box gives outputs of a quantised network, run in integer arithmetic, within the claimed bounds, and no accumulator overflows | [Quantised neural networks in integer arithmetic: output bounds over a box of inputs](kinds/quantized-net-bounds.md) |
| `"quantized-net-gap"` | at every input of a box, a quantised network run in integer arithmetic on the quantised input gives dequantised outputs within the claimed gaps of its reference network at the same input | [Quantised neural networks: the gap to their reference network](kinds/quantized-net-gap.md) |
| `"relu-bounds"` | every input in a box gives outputs of a feed-forward ReLU network within the claimed bounds | [Neural networks: output bounds over a box of inputs](kinds/relu-bounds.md) |
| `"relu-deployed"` | every input in a box (cut by linear constraints, if given) gives outputs of a feed-forward ReLU network, **as run** in floating point or in integers, with `objective · y ≤ bound` (and each further claim; or at least one of several claims) | [Neural networks: a property of the network as deployed](kinds/relu-deployed.md) |
| `"relu-equivalence"` | at every input of a box, two feed-forward ReLU networks of the same shape (a network and its pruned, rounded or fused copy), both in exact arithmetic, give outputs within the claimed gaps of each other | [Neural networks: equivalence of two networks over a box](kinds/relu-equivalence.md) |
| `"relu-float-bounds"` | every input in a box gives outputs of a feed-forward ReLU network, run in a binary floating-point format, within the claimed bounds | [Neural networks run in floating point: output bounds over a box of inputs](kinds/relu-float-bounds.md) |
| `"relu-float-gap"` | at every input of a box, a feed-forward ReLU network run in a binary floating-point format gives outputs within the claimed gaps of the same network in exact arithmetic | [Neural networks: the gap between floating point and exact arithmetic](kinds/relu-float-gap.md) |
| `"relu-proof"` | every input in a box (cut by linear constraints, if given) gives an output `y` of a feed-forward ReLU network with `objective · y ≤ bound` (and each further claim; or at least one of several claims), proved by case splits, lemmas and Farkas multipliers | [Neural networks: a property proved by case splits on neurons](kinds/relu-proof.md) |
| `"risk-informed-credibility"` | a credibility plan or assessment is consistent with its model risk: the risk follows from the grades, every level below the commensurate one has a rationale, and every assessed level reaches its goal | [Risk-informed credibility (FDA 2023 guidance)](kinds/risk-informed-credibility.md) |
| `"robust"` | a design formula stays within limits for every value of its inputs in their ranges | [Robust check certificates](kinds/robust.md) |
| `"root"` | an equation has a solution in a given range, for every value of the other inputs | [Root certificates](kinds/root.md) |
| `"sample-mean-bound"` | independent samples of a quantity with known limits show, at confidence `1 − α`, that its true mean is at most (or at least) a bound | [Sample mean bound certificates](kinds/sample-mean-bound.md) |
| `"shakedown"` | a ductile structure settles into an elastic answer under loads that vary again and again in a range, with a bound of its total plastic work; or it never stops yielding | [Shakedown certificates](kinds/shakedown.md) |
| `"signal-requirement"` | a requirement with times (signal temporal logic) holds, or is violated, on a recorded run | [Requirements with times on recorded signals](kinds/signal-requirement.md) |
| `"similitude"` | the model and the prototype have the same value of every matched group, and the prediction gives the prototype the model's value of the group that holds the measured quantity | [Scale models: similitude and the prediction for the prototype](kinds/similitude.md) |
| `"smoothing-radius"` | at a confidence `1 − risk`, the most frequent answer of a classifier to noisy copies of an input stays the same for every input within a radius | [A classifier of any size keeps its answer within a radius, at a confidence](kinds/smoothing-radius.md) |
| `"sobol-indices"` | an uncertain input of a polynomial model explains at least, or at most, a share of the variance | [Which inputs of a model matter (Sobol' indices)](kinds/sobol-indices.md) |
| `"sos-lyapunov"` | a polynomial system `ẋ = f(x)` has a polynomial Lyapunov function: every state bounded, or decaying | [Sum-of-squares certificates for polynomial systems](kinds/sos-lyapunov.md) |
| `"sos-region"` | a polynomial system is stable inside a region `V(x) < c` (region of attraction) | [Region-of-attraction certificates](kinds/sos-region.md) |
| `"sparse-model"` | a model with few terms fits measured data within a tolerance, and (optionally) no term can be dropped or no model with fewer terms fits | [Sparse model certificates](kinds/sparse-model.md) |
| `"sparse-system"` | the same for a large sparse symmetric model (finite elements, networks), with a rounded Cholesky factor | [Sparse system certificates](kinds/sparse-system.md) |
| `"state-machine"` | a state machine with integer variables is deterministic, has no deadlock, and reaches every state | [State machines: deterministic, free of deadlock, every state reachable](kinds/state-machine.md) |
| `"tet-error"` | the energy of the error of an approximate solution in a solid made of tetrahedra is at most `tol²` | [Tet-error certificates](kinds/tet-error.md) |
| `"tet-heat-error"` | at every time after 0, the error in stored heat of a computed temperature in a solid made of tetrahedra is at most `tol²` | [Tet-heat-error certificates](kinds/tet-heat-error.md) |
| `"tolerance"` | a weighted sum of parts with tolerances stays within limits | [Tolerance certificates](kinds/tolerance.md) |
| `"training-step"` | the stored weights of a ReLU network after one step of training are the step of gradient descent on the stated batch, within a tolerance | [Training step certificates](kinds/training-step.md) |
| `"trajectory"` | every true solution of a differential equation stays near a solver's path and within limits | [Trajectory certificates](kinds/trajectory.md) |
| `"tree-ensemble-proof"` | for every input in a box, the outputs of an ensemble of decision trees meet linear claims, one output stays above another, or raising one input never lowers (or raises) an output | [Decision trees, random forests and boosted ensembles: claims for every input of a box](kinds/tree-ensemble-proof.md) |
| `"tri-error"` | the energy of the error of an approximate solution on a mesh of triangles is at most `tol²` | [Tri-error certificates](kinds/tri-error.md) |
| `"turbine"` | a steam flow through a turbine gives a shaft power (IAPWS-IF97 values) | [Boiler and turbine certificates](kinds/boiler.md) |
| `"unit-consistency"` | every equation of a program has the same dimension on both sides, and every coefficient is the one its units require | [Units in equations: consistent dimensions, exact conversions](kinds/unit-consistency.md) |
| `"validation-comparison"` | the model error of a simulation, compared with one experimental value, is at most a required bound, given the numerical, input and experimental uncertainties | [Validation comparison: model error from one experiment](kinds/validation-comparison.md) |
| `"variety-reduction"` | a few part types serve every use, and no choice of as many types is cheaper by more than a proved gap | [Variety reduction certificates](kinds/variety-reduction.md) |
| `"vipr"` | a proof of a mixed-integer linear program: infeasible, or the optimum is within bounds | [Proofs of mixed-integer linear programs (VIPR)](kinds/vipr.md) |
| `"vnnlib-proof"` | no input of a feed-forward ReLU network, with the output it gives, meets all the assertions of a VNN-LIB file (the query is `unsat`) | [Neural networks: a VNN-LIB property](kinds/vnnlib-proof.md) |
| `"water"` | a water or steam state agrees with IAPWS-IF97, inside its range | [Water certificates](kinds/water.md) |
| `"wet-steam"` | the enthalpy of wet steam (IAPWS-IF97 on the saturation line) | [Wet steam certificates](kinds/wet-steam.md) |
| `"wet-turbine"` | a steam flow through a turbine with a wet outlet gives a shaft power | [Wet steam certificates](kinds/wet-steam.md) |

### Aerospace engineering

| `kind` | Claim | Page |
|---|---|---|
| `"breguet-range"` | an aircraft in cruise flies at least a given distance (Breguet range) | [Aircraft range certificates](kinds/breguet-range.md) |
| `"eclipse-battery"` | a spacecraft battery carries its load through an eclipse within its depth of discharge | [Eclipse battery certificates](kinds/eclipse-battery.md) |
| `"escape-speed"` | a body moving at a speed at a distance from a planet escapes it, and so from any greater distance | [Escape speed certificates](kinds/escape-speed.md) |
| `"glide-reach"` | an aircraft without power reaches a landing site from a height, and from any greater height | [Glide reach certificates](kinds/glide-reach.md) |
| `"light-tie"` | a tie carrying a force over a length weighs at most a mass, and so does one of any material with a higher specific strength | [Lightweight tie certificates](kinds/light-tie.md) |
| `"orbit-transfer"` | the two-burn (Hohmann) transfer between two round orbits needs at most the push available | [Orbit transfer certificates](kinds/orbit-transfer.md) |
| `"rocket-delta-v"` | a rocket stage gains at least a speed while its mass falls from one value to another | [Rocket Δv certificates](kinds/rocket-delta-v.md) |
| `"rocket-thrust"` | a rocket engine gives at least a thrust at an ambient pressure and at every lower one | [Rocket thrust certificates](kinds/rocket-thrust.md) |
| `"stagnation-temperature"` | the air stopped on the nose of a vehicle stays at or below a temperature, at every Mach number up to the one given | [Stagnation temperature certificates](kinds/stagnation-temperature.md) |
| `"stall"` | a speed is above the stall speed | [Stall certificates](kinds/stall.md) |
| `"torsion-box"` | the shear stress in a closed thin-walled section under torque is within an allowed stress | [Torsion box certificates](kinds/torsion-box.md) |
| `"true-airspeed"` | the true airspeed stays at most a limit, at this air density and in any denser air | [True airspeed certificates](kinds/true-airspeed.md) |
| `"turn-radius"` | an aircraft turning level at a speed with a load factor turns within a radius, and so with any higher load factor | [Level turn radius certificates](kinds/turn-radius.md) |
| `"weight-balance"` | a loaded aircraft is within its mass and centre of gravity limits | [Weight and balance certificates](kinds/weight-balance.md) |

### Automotive engineering

| `kind` | Claim | Page |
|---|---|---|
| `"braking"` | a car stops within a free distance | [Braking certificates](kinds/braking.md) |
| `"charge-time"` | charging an energy at a power takes at most a time, and so with any more powerful charger | [Charging time certificates](kinds/charge-time.md) |
| `"cornering"` | a car takes a flat curve at a given speed without sliding and without tipping | [Cornering certificates](kinds/cornering.md) |
| `"crash-pulse"` | stopping from a speed over a crush distance decelerates on average by at most a value, and so with any longer crush | [Crash pulse certificates](kinds/crash-pulse.md) |
| `"engine-efficiency"` | an engine has at least an efficiency, and so does any engine burning less fuel per kWh | [Engine efficiency certificates](kinds/engine-efficiency.md) |
| `"ev-range"` | an electric car goes at least a given distance on one charge, at a steady speed and every lower one | [Electric car range certificates](kinds/ev-range.md) |
| `"following"` | a car behind stops before the car in front does | [Following certificates](kinds/following.md) |
| `"grade"` | a vehicle can climb a grade | [Grade certificates](kinds/grade.md) |
| `"regen-energy"` | regenerative braking returns at least an energy, never more than the kinetic energy released | [Regenerative braking certificates](kinds/regen-energy.md) |
| `"road-power"` | a vehicle holds a speed on a level road with the power available at its wheels | [Road power certificates](kinds/road-power.md) |
| `"rollover-threshold"` | a rigid vehicle does not lift its inner wheels below a lateral acceleration | [Static rollover threshold certificates](kinds/rollover-threshold.md) |
| `"speedometer-error"` | with tyres of another diameter, the true speed stays at most a limit whenever the speedometer shows at most a speed | [Speedometer error certificates](kinds/speedometer-error.md) |
| `"stiff-tie-mass"` | a tie with a given stiffness weighs at most a mass, in this material and in any with a lower density-to-modulus ratio | [Stiff tie mass certificates](kinds/stiff-tie-mass.md) |
| `"tractive-force"` | an engine torque through a gear ratio pushes the vehicle with at least a force at the wheels, and so with any higher ratio | [Tractive force certificates](kinds/tractive-force.md) |

### Banking, finance and investment

| `kind` | Claim | Page |
|---|---|---|
| `"bond-price"` | a bond is worth at least a given price at a yield, and at any lower yield | [Bond price certificates](kinds/bond-price.md) |
| `"break-even"` | a planned quantity makes no loss | [Break-even certificates](kinds/break-even.md) |
| `"capital-ratio"` | a bank's capital is at least a minimum share of its risk-weighted assets | [Capital ratio certificates](kinds/capital-ratio.md) |
| `"carbon-abatement"` | a project that avoids CO₂ pays for itself at a carbon price, and at any higher price | [Carbon abatement certificates](kinds/carbon-abatement.md) |
| `"cash-flow"` | exact NPV; an IRR lies in a bracket (unique for conventional cash flows) | [Cash-flow certificates](kinds/cash-flow.md) |
| `"compound-return"` | two successive returns compound to at least a return, in either order | [Compounded return certificates](kinds/compound-return.md) |
| `"endowment-spending"` | a fund growing by `g` a year and spending a share `s` each year keeps its value | [Endowment spending certificates](kinds/endowment-spending.md) |
| `"expected-loss"` | a loan's expected loss is at most an amount, and so with any lower probability of default | [Expected credit loss certificates](kinds/expected-loss.md) |
| `"forward-rate"` | the forward exchange rate given by interest rate parity lies in a range | [Forward exchange rate certificates](kinds/forward-rate.md) |
| `"insurance-pool"` | a pool of independent policies keeps the variance of the average loss at most a value, and so does any larger pool | [Insurance pool certificates](kinds/insurance-pool.md) |
| `"loan"` | equal payments repay a loan in time | [Loan certificates](kinds/loan.md) |
| `"portfolio-risk"` | a two-asset portfolio has at most a volatility, never more than the weighted volatilities | [Two-asset portfolio risk certificates](kinds/portfolio-risk.md) |
| `"real-rate"` | a nominal rate with an inflation gives at least a real rate (Fisher) | [Real interest rate certificates](kinds/real-rate.md) |
| `"savings-goal"` | a sum invested at a compound rate reaches a goal after a number of periods, and so at any higher rate | [Savings goal certificates](kinds/savings-goal.md) |

### Biomedical engineering

| `kind` | Claim | Page |
|---|---|---|
| `"activation-times"` | the activation times, action potential durations and conduction velocities stated for some voltage traces are those of the traces | [Activation times, action potential duration and conduction velocity](kinds/activation-times.md) |
| `"bioprint-shear"` | cells pushed through a printing nozzle feel at most a wall shear stress | [Bioprinting nozzle shear certificates](kinds/bioprint-shear.md) |
| `"bone-strain"` | a bone under a stress strains within a band given with the certificate | [Bone strain zone certificates](kinds/bone-strain.md) |
| `"cardiac-bath-convergence"` | a bidomain solver with a conductive bath converges to the exact solution of an FDA test problem at its formal order, for the voltage and the extracellular potential | [Cardiac electrophysiology: convergence on the FDA bidomain-with-bath problems](kinds/cardiac-bath-convergence.md) |
| `"cardiac-ep-convergence"` | a cardiac electrophysiology solver converges to the exact solution of an FDA test problem at its formal order | [Cardiac electrophysiology: convergence on the FDA test problems](kinds/cardiac-ep-convergence.md) |
| `"cardiac-output"` | the blood flow is at least a value, from the oxygen used and the oxygen in arterial and venous blood | [Cardiac output certificates](kinds/cardiac-output.md) |
| `"dose-accumulation"` | repeated equal doses never raise the peak concentration above a limit | [Repeated dosing certificates](kinds/dose-accumulation.md) |
| `"dosing"` | repeated doses stay between two concentrations (not medical advice) | [Dosing certificates](kinds/dosing.md) |
| `"dye-dilution"` | a flow measured by indicator dilution (cardiac output, river discharge) is between two values | [Indicator dilution certificates](kinds/dye-dilution.md) |
| `"guccione-stress"` | the passive stress (and strain energy) a code gives at some deformations is that of the Guccione law of myocardium | [Guccione law stress](kinds/guccione-stress.md) |
| `"guccione-uniaxial"` | the nominal stress a mechanics code gives for a block of Guccione material stretched along its fibres is the exact incompressible one | [Guccione law: uniaxial fibre stretch of an incompressible block](kinds/guccione-uniaxial.md) |
| `"heart-rate-range"` | every beat of a recording has a rate inside a range | [Heart rate range certificates](kinds/heart-rate-range.md) |
| `"implant-share"` | a bone with an implant alongside still carries at least a share of the load | [Stress shielding certificates](kinds/implant-share.md) |
| `"infusion-dose"` | an infusion pump set to a rate gives, over a time, a dose between two values | [Infusion dose certificates](kinds/infusion-dose.md) |
| `"muscle-force"` | holding a weight needs at most a muscle force, and the joint carries at most that force less the weight | [Muscle force certificates](kinds/muscle-force.md) |
| `"niederer-benchmark"` | a code ran the N-version benchmark with the set-up of Niederer et al. (2011), and the grid convergence index of its activation time at `P8` is at most the claimed uncertainty | [Cardiac electrophysiology: the N-version benchmark of Niederer et al. (2011)](kinds/niederer-benchmark.md) |
| `"ramp"` | a ramp is no steeper than allowed | [Ramp certificates](kinds/ramp.md) |
| `"scaffold"` | oxygen reaches every cell of a scaffold fed from one face | [Scaffold certificates](kinds/scaffold.md) |
| `"stimulus-current"` | a stimulator reaches the threshold of a nerve or muscle within its current limit, with a pulse width and every longer one | [Nerve stimulus certificates](kinds/stimulus-current.md) |
| `"ultrasound-echo"` | at the border of two materials at most a given share of the ultrasound energy is sent back | [Ultrasound echo certificates](kinds/ultrasound-echo.md) |

### Building

| `kind` | Claim | Page |
|---|---|---|
| `"bill"` | a bill of quantities stays within a budget | [Bill certificates](kinds/bill.md) |
| `"clash"` | the list of clashes of a building model is exactly right | [Clash certificates](kinds/clash.md) |
| `"cost-index"` | a cost brought to another date with a price index stays within a budget, also through any intermediate index | [Cost index update certificates](kinds/cost-index.md) |
| `"crew-duration"` | a number of crews finishes a quantity of work within a time, and so do more crews | [Crew duration certificates](kinds/crew-duration.md) |
| `"earned-value"` | a project's forecast cost at completion stays within a cap | [Earned value forecast certificates](kinds/earned-value.md) |
| `"egress-width"` | the exits of a room or a floor are wide enough for its occupants | [Egress width certificates](kinds/egress-width.md) |
| `"heat-loss"` | the heating of a building is strong enough | [Heat loss certificates](kinds/heat-loss.md) |
| `"hot-water"` | heating water uses at most an energy, and so does any more efficient heater | [Hot water energy certificates](kinds/hot-water.md) |
| `"lighting-count"` | a number of luminaires gives a room at least a mean illuminance, and so do more | [Lighting count certificates](kinds/lighting-count.md) |
| `"model-references"` | the references of a building model hold, and every structural element rests on a foundation through a chain of supports | [Model-references certificates](kinds/model-references.md) |
| `"rain-harvest"` | a roof collects at least a demand of rainwater over a period, and so does any larger roof | [Rainwater harvesting certificates](kinds/rain-harvest.md) |
| `"reverberation"` | a room's echo dies away fast enough (Sabine) | [Reverberation certificates](kinds/reverberation.md) |
| `"solar-gain"` | a window lets in at most a solar gain, and so does any more shaded window | [Window solar gain certificates](kinds/solar-gain.md) |
| `"ventilation-flow"` | a fresh air flow meets both the air changes and the air per person required for a room | [Ventilation flow certificates](kinds/ventilation-flow.md) |

### Chemical engineering

| `kind` | Claim | Page |
|---|---|---|
| `"battery-pack"` | a battery pack holds at least an energy and runs at least a time at a current | [Battery pack certificates](kinds/battery-pack.md) |
| `"capture-intensity"` | a power plant with carbon capture emits at most a mass of CO₂ per useful MWh, and so with any larger captured share | [Carbon capture intensity certificates](kinds/capture-intensity.md) |
| `"chemical-equilibrium"` | a chemical reaction stops inside a bracket | [Chemical equilibrium certificates](kinds/chemical-equilibrium.md) |
| `"column"` | a distillation column has enough ideal stages | [Column certificates](kinds/column.md) |
| `"combustion-air"` | a burner supplies at least a given ratio of the oxygen needed to burn a fuel completely, so oxygen is left over | [Combustion air certificates](kinds/combustion-air.md) |
| `"flame-temperature"` | the adiabatic flame temperature of a fuel burnt completely in air lies between two temperatures | [Flame temperature certificates](kinds/flame-temperature.md) |
| `"flash"` | the share of vapour of a mixture lies in a bracket | [Flash certificates](kinds/flash.md) |
| `"packed-bed"` | a fluid crossing a bed of particles loses at most a given pressure (Ergun) | [Packed bed pressure drop certificates](kinds/packed-bed.md) |
| `"reactor-conversion"` | stirred tanks in a row, or a tube, convert at least a share of a reactant (first order reaction) | [Reactor conversion certificates](kinds/reactor-conversion.md) |
| `"reactor-temperature"` | every steady state of a cooled stirred tank with these data is at most at a temperature | [Cooled reactor temperature certificates](kinds/reactor-temperature.md) |
| `"sludge-age"` | an activated sludge tank keeps its sludge at least a number of days and its food-to-microorganism ratio at most a value | [Activated sludge certificates](kinds/sludge-age.md) |
| `"step-response"` | a first-order process has made at least a share of its change a time after a step, and at every later time | [First-order step response certificates](kinds/step-response.md) |
| `"stream-mix"` | mixing two streams gives a concentration at most a limit | [Two-stream mixing certificates](kinds/stream-mix.md) |
| `"treatment-train"` | stages of treatment in series remove at least a share of a contaminant | [Treatment train certificates](kinds/treatment-train.md) |

### Civil engineering

| `kind` | Claim | Page |
|---|---|---|
| `"beam"` | bending stress and deflection stay within limits | [Beam certificates](kinds/beam.md) |
| `"cable"` | a cable carries a uniform load and does not sag too much | [Cable certificates](kinds/cable.md) |
| `"concrete-section"` | a reinforced concrete section carries a moment and its steel yields first (no standard is checked) | [Concrete section certificates](kinds/concrete-section.md) |
| `"evacuation"` | a schedule takes everyone in a building to a place of safety within a number of steps, within the time available | [Evacuation certificates](kinds/evacuation.md) |
| `"footing"` | pressure and settlement of a footing within limits | [Footing certificates](kinds/footing.md) |
| `"frame"` | a plane frame is in equilibrium and its members are strong enough | [Frame certificates](kinds/frame.md) |
| `"frame-capacity-design"` | in every state of a plane frame in equilibrium with its loads whose plastic hinges are within their overstrength, every protected part holds, each demand proved from equilibrium | [Frame capacity design certificates](kinds/frame-capacity-design.md) |
| `"frame-collapse"` | a ductile plane frame carries a required factor of its loads, with its collapse factor bracketed | [Frame plastic collapse certificates](kinds/frame-collapse.md) |
| `"frame-ductile"` | every member of a plane frame yields in bending before its shear strength is reached, and listed joints have stronger columns than beams | [Frame capacity design (ductile before brittle) certificates](kinds/frame-ductile.md) |
| `"frame-removal"` | a plane frame stands without each listed member (a column lost in an accident), by the static theorem | [Frame removal (alternate load path) certificates](kinds/frame-removal.md) |
| `"joists"` | each floor joist bends less than its limit | [Joist certificates](kinds/joists.md) |
| `"lifts"` | each crane lift is within the crane's load chart | [Lift certificates](kinds/lifts.md) |
| `"pipe-network"` | a water network state satisfies continuity exactly and energy within a tolerance; with elevations, the pressure at the nodes stays within limits in the exact steady state | [Pipe network certificates](kinds/pipe-network.md) |
| `"rc-interaction"` | planes of strain of a reinforced concrete section, each within the strain limits, give exactly the claimed axial force and moment (points of its interaction diagram; no code rule) | [Reinforced concrete interaction certificates](kinds/rc-interaction.md) |
| `"retaining-wall"` | a gravity retaining wall neither slides nor tips over | [Retaining wall certificates](kinds/retaining-wall.md) |
| `"space-frame"` | a frame in three dimensions is in equilibrium (six components at every member and node) and every member is strong enough in its own axes (axial force, two shears, torque, two bending moments) | [Space frame certificates](kinds/space-frame.md) |
| `"storeys"` | a building pushed sideways by given forces is strong and stiff enough (no standard is checked) | [Storeys certificates](kinds/storeys.md) |
| `"truss-design"` | equilibrium, plus member strength and a named buckling law | [Design certificates](kinds/truss-design.md) |
| `"truss-equilibrium"` | a given state is in static equilibrium | [Equilibrium certificates](kinds/truss-equilibrium.md) |
| `"truss-stability"` | the truss carries every load (or is a mechanism) | [Stability certificates](kinds/truss-stability.md) |

### Communications engineering

| `kind` | Claim | Page |
|---|---|---|
| `"aloha-throughput"` | pure ALOHA at an offered load gets at least a throughput, at most `1/(2e)` | [ALOHA throughput certificates](kinds/aloha-throughput.md) |
| `"diffusion-time"` | molecules sent as a message cover a distance within a time, and so every shorter distance | [Molecular message time certificates](kinds/diffusion-time.md) |
| `"eirp-limit"` | a transmitter with its antenna radiates at most a limit of EIRP, and so at any lower power | [EIRP limit certificates](kinds/eirp-limit.md) |
| `"erlang"` | enough lines: the share of blocked calls stays below a target | [Erlang certificates](kinds/erlang.md) |
| `"far-field"` | a point lies in the far field of an antenna, and so does every point farther away | [Far-field distance certificates](kinds/far-field.md) |
| `"fibre"` | an optical fibre link delivers enough light, with a margin | [Fibre certificates](kinds/fibre.md) |
| `"link-window"` | a data link with a sliding window is busy at least a given share of the time | [Sliding window certificates](kinds/link-window.md) |
| `"nyquist-rate"` | a channel of a given bandwidth carries a bit rate with `2ᵏ` signal levels (Nyquist) | [Bit rate certificates](kinds/nyquist-rate.md) |
| `"orbit-period"` | a satellite on a circular orbit of a given radius goes round in at most a time | [Orbit period certificates](kinds/orbit-period.md) |
| `"quantise-error"` | rounding samples to a step keeps every sample within a tolerance | [Quantisation error certificates](kinds/quantise-error.md) |
| `"queue-delay"` | packets wait at most a mean time in a single-server queue, and so with less traffic; Little's law holds | [Queue delay certificates](kinds/queue-delay.md) |
| `"radio-link"` | a free-space radio link delivers at least the receiver's sensitivity times a margin, at a distance and every shorter one | [Radio link certificates](kinds/radio-link.md) |
| `"repetition-code"` | sending each bit three times with a majority vote fails at most with a probability, never more than one copy | [Repetition code certificates](kinds/repetition-code.md) |
| `"route"` | no route between two places is shorter | [Route certificates](kinds/route.md) |

### Control engineering, mechatronics and robotics

| `kind` | Claim | Page |
|---|---|---|
| `"ctlti-bounded-real"` | the same in continuous time | [Energy gain (bounded-real) certificates](kinds/dlti-bounded-real.md) |
| `"ctlti-h2"` | the squared `H₂` norm is at most `ν` | [H2 norm certificates](kinds/dlti-h2.md) |
| `"ctlti-invariant-ellipsoid"` | a region of starting states that the closed loop never leaves under bounded disturbances, with every command and state within its limits there | [Invariant ellipsoid certificates](kinds/dlti-invariant-ellipsoid.md) |
| `"ctlti-passivity"` | the system cannot create energy (passive, with excesses `ν`, `ρ`) | [Passivity certificates](kinds/dlti-passivity.md) |
| `"ctlti-popov"` | `ẋ = A x + B f(C x)` is stable for every fixed continuous `f` in the sectors `[0, k]` (Popov criterion) | [Sector nonlinearity certificates](kinds/dlti-sector.md) |
| `"ctlti-sector"` | the same in continuous time, `ẋ = A x + B φ(t)` | [Sector nonlinearity certificates](kinds/dlti-sector.md) |
| `"dlti-bounded-real"` | the energy gain (`H∞`) from `w` to `z` is at most `γ` | [Energy gain (bounded-real) certificates](kinds/dlti-bounded-real.md) |
| `"dlti-contraction"` | any two motions of a system with nonlinearities whose slopes stay within bounds approach each other, whatever the common input | [Contraction certificates](kinds/dlti-contraction.md) |
| `"dlti-dwell-time-disturbance"` | `x[k+1] = A_{s(k)} x + B_{s(k)} w` stays bounded when switches are at least `τ` steps apart and `|w|² ≤ μ` | [Dwell-time certificates](kinds/dlti-dwell-time.md) |
| `"dlti-h2"` | the squared `H₂` norm is at most `ν` | [H2 norm certificates](kinds/dlti-h2.md) |
| `"dlti-invariant-ellipsoid"` | a region of starting states that the closed loop never leaves under bounded disturbances, with every command and state within its limits there | [Invariant ellipsoid certificates](kinds/dlti-invariant-ellipsoid.md) |
| `"dlti-lqr"` | a state feedback `u = F x` costs at most `x₀ᵀPx₀`, no input sequence costs less than `x₀ᵀPl x₀`, so the gain is within `1 + gap` of the best (linear-quadratic regulator) | [Optimal control (LQR) certificates](kinds/dlti-lqr.md) |
| `"dlti-passivity"` | the system cannot create energy (passive, with excesses `ν`, `ρ`) | [Passivity certificates](kinds/dlti-passivity.md) |
| `"dlti-sector"` | `x[k+1] = A x + B φ`, `y = C x`, is stable for every nonlinearity `φ` in the sectors (saturation, dead zone, uncertain gain) | [Sector nonlinearity certificates](kinds/dlti-sector.md) |
| `"dlti-small-gain"` | two systems in a loop, each with a proved energy gain, `γ₁γ₂ < 1`: the loop cannot build up energy (robust stability against unmodelled dynamics) | [Small-gain certificates](kinds/dlti-small-gain.md) |
| `"dlti-switched-invariant-ellipsoid"` | the same for a closed loop that changes among several modes at every step | [Invariant ellipsoid certificates](kinds/dlti-invariant-ellipsoid.md) |
| `"drift"` | a controlled machine never goes beyond its limits | [Drift certificates](kinds/drift.md) |
| `"feedback-linearization"` | a feedback makes a polynomial system exactly linear in new coordinates (`ż = A z + B v`); with a gain and a Lyapunov certificate, the coordinates decay | [Feedback linearization certificates](kinds/feedback-linearization.md) |
| `"fixed-point-controller"` | a state feedback computed with integers keeps every state within its bound, and its readings and accumulators within their integer types, at every step | [Fixed-point controller certificates](kinds/fixed-point-controller.md) |
| `"motion-profile"` | a trapezoidal move covers a distance within a time limit | [Motion profile certificates](kinds/motion-profile.md) |
| `"neural-loop"` | the state of a plant steered by a neural network, linear or not, stays in a chain of regions, and meets its limits, at every step (at every instant for a differential equation), whatever the disturbances and errors within their bounds | [A plant steered by a neural network, at every step or at every instant](kinds/neural-loop.md) |
| `"pid"` | a controller with three actions keeps a mass stable | [PID certificates](kinds/pid.md) |
| `"response-time-jitter"` | a control loop is stable for every sequence of response times of its task up to a bound, the delay changing at every step | [Response-time certificates](kinds/response-time-jitter.md) |
| `"robot-clearance"` | the bodies of a robot keep a distance from each other and from what is around them at every time of a motion | [Clearance of a robot over its motion](kinds/robot-clearance.md) |
| `"robot-inertia"` | a real body can have the mass, the centre of mass and the inertia given for each link of a robot | [Mass and inertia of robot links](kinds/robot-inertia.md) |
| `"robot-pose"` | points of a robot's tool stay within a tolerance of their targets for every combination of the errors of its joints and lengths | [Accuracy of a robot](kinds/robot-pose.md) |
| `"robot-separation"` | a robot slows down in steps, and stands still before a person who comes nearer is too near | [Distance between a robot and a person](kinds/robot-separation.md) |
| `"robot-speed"` | points of a robot, and its joints, stay within their largest speeds and accelerations at every time of a motion | [Speeds of a robot over a motion](kinds/robot-speed.md) |
| `"robot-torque"` | at every time of a motion, no joint of a robot needs more than its largest torque to move the links against gravity | [Torques that a robot needs for a motion](kinds/robot-torque.md) |
| `"servo-tracking"` | a servo's following error and command correction stay within their limits at every step, for every planned motion of the model, under bounded loads and feedforward errors | [Position control (servo) certificates](kinds/servo-tracking.md) |
| `"sliding-mode"` | a sliding-mode design reaches its boundary layer in time and keeps the tracking error bounded, for every model error within a bound | [Sliding-mode control certificates](kinds/sliding-mode.md) |

### Electrical engineering

| `kind` | Claim | Page |
|---|---|---|
| `"ac-grid"` | a grid in alternating current gives the powers asked, within its limits | [AC grid certificates](kinds/ac-grid.md) |
| `"ac-power-flow"` | for every load in its range, exactly one set of bus voltages in a box around a solver's answer solves the AC power-flow equations | [AC power-flow certificates](kinds/ac-power-flow.md) |
| `"cables"` | every circuit stays within its voltage-drop limit | [Cable voltage-drop certificates](kinds/cables.md) |
| `"circuit"` | currents and voltages of a linear circuit stay within limits | [Circuit certificates](kinds/circuit.md) |
| `"circuit-topology"` | every load of a one-line diagram is fed and protected, and no cable or device carries more than its rating for any currents within the design ones | [Circuit-topology certificates](kinds/circuit-topology.md) |
| `"dc-motor-speed"` | every steady state of a DC motor under a load torque turns at least at a speed, with a mechanical power at most `V²/(4R)` | [DC motor speed certificates](kinds/dc-motor-speed.md) |
| `"dc-power-flow"` | a DC power flow solution with every line within its limit (optionally N−1 secure) | [DC power flow certificates](kinds/dc-power-flow.md) |
| `"grid-cascade"` | after some lines of a power grid are lost, the cascade of trips stops, with the load shed within a bound | [Grid cascade certificates](kinds/grid-cascade.md) |
| `"hydro-power"` | a small hydro plant gives at least a power at a flow, and so at its best flow | [Hydro power certificates](kinds/hydro-power.md) |
| `"line-loss"` | a line delivering a power at a voltage loses at most a power, and less at a higher voltage | [Line loss certificates](kinds/line-loss.md) |
| `"load-power"` | a source with an internal resistance gives a load at least a power | [Load power certificates](kinds/load-power.md) |
| `"plate-capacitor"` | two parallel plates hold at least a capacitance | [Plate capacitor certificates](kinds/plate-capacitor.md) |
| `"pv-string"` | a solar string stays below the inverter limit on the coldest day | [Solar string certificates](kinds/pv-string.md) |
| `"storage"` | solar panels and a battery meet a demand | [Storage certificates](kinds/storage.md) |
| `"transformer-efficiency"` | a transformer is at least a given efficiency at a load, and so at its best load | [Transformer efficiency certificates](kinds/transformer-efficiency.md) |

### Electronics, sensors and digital hardware

| `kind` | Claim | Page |
|---|---|---|
| `"adc-resolution"` | an analogue-to-digital converter has a step at most a size, and every reading is within one step below the input | [ADC resolution certificates](kinds/adc-resolution.md) |
| `"amdahl-speedup"` | a program speeds up at least by a factor on a number of processors | [Parallel speed-up certificates](kinds/amdahl-speedup.md) |
| `"amplifier"` | the gain of an amplifier with feedback stays within limits | [Amplifier certificates](kinds/amplifier.md) |
| `"divider"` | the output of a voltage divider stays in a window for every resistor value within tolerance | [Divider certificates](kinds/divider.md) |
| `"gate-budget"` | a quantum circuit succeeds with at least a probability, and so does any shorter one | [Quantum gate error budget certificates](kinds/gate-budget.md) |
| `"logic"` | two circuits of NAND gates give the same outputs | [Logic certificates](kinds/logic.md) |
| `"logic-arithmetic"` | a netlist computes a formula over words of bits (for example a multiplier) | [Logic-arithmetic certificates](kinds/logic-arithmetic.md) |
| `"logic-equivalence"` | two netlists give the same outputs and the same next state, for every input and every state | [Logic-equivalence certificates](kinds/logic-equivalence.md) |
| `"logic-levels"` | each chip input reads the output driving it right, and is never overdriven | [Logic-level certificates](kinds/logic-levels.md) |
| `"logic-property"` | some signals of a circuit with flip-flops are 1 at every clock step after reset, for every input sequence | [Logic-property certificates](kinds/logic-property.md) |
| `"logic-schematic"` | the inputs and the state fix the value of every net of a logic schematic (it cannot oscillate or latch on its own) | [Logic-schematic certificates](kinds/logic-schematic.md) |
| `"loop-load"` | a 4–20 mA loop can drive its full-scale current through the loop resistance | [Current loop load certificates](kinds/loop-load.md) |
| `"solar-efficiency"` | a solar cell converts at least a share of the light, with a fill factor at most 1 | [Solar cell efficiency certificates](kinds/solar-efficiency.md) |
| `"switching-power"` | a digital chip uses at most a dynamic power | [Switching power certificates](kinds/switching-power.md) |

### Engineering practice and education

| `kind` | Claim | Page |
|---|---|---|
| `"assembly"` | an assembly order exists; what must come off to reach a part | [Assembly certificates](kinds/assembly.md) |
| `"assurance-case"` | an argument in the Goal Structuring Notation has only the links GSN permits, no circular support, and every line of it ends at evidence that passes | [Assurance cases (GSN): every claim rests on passing evidence](kinds/assurance-case.md) |
| `"availability"` | a system works at least a target share of the time | [Availability certificates](kinds/availability.md) |
| `"budget"` | mass, power or cost adds up within every allocation of a tree of subsystems | [Budget certificates](kinds/budget.md) |
| `"calibration-chain"` | each step of a calibration chain is within its limit | [Calibration-chain certificates](kinds/calibration-chain.md) |
| `"capacity"` | every item carries its demand | [Capacity certificates](kinds/capacity.md) |
| `"derating"` | every part stays within its derated rating; parts no longer made are flagged | [Derating certificates](kinds/derating.md) |
| `"end-of-life"` | enough of a product's mass is reused or recycled | [End-of-life certificates](kinds/end-of-life.md) |
| `"failure-tolerance"` | a network keeps a source and a target connected after any `failures` failed links (or parts) | [Failure tolerance (k failures of a network) certificates](kinds/failure-tolerance.md) |
| `"fault-spread"` | no fault can reach a hazard, given what affects what and the barriers | [Fault-spread certificates](kinds/fault-spread.md) |
| `"fmea"` | a table of failure modes is complete and every serious mode has an action | [FMEA certificates](kinds/fmea.md) |
| `"mcdc-coverage"` | a set of test vectors reaches unique-cause modified condition/decision coverage of a Boolean decision | [MC/DC coverage certificates](kinds/mcdc-coverage.md) |
| `"mix-ups"` | no part fits another's place, none goes in the wrong way round | [Mix-up certificates](kinds/mix-ups.md) |
| `"operating-range"` | every part is rated for the conditions of the place where it is used | [Operating-range certificates](kinds/operating-range.md) |
| `"requirements"` | every requirement is shown by passing evidence, or split into requirements that are | [Requirements certificates](kinds/requirements.md) |
| `"risk"` | the chance of an accident is below a limit | [Risk certificates](kinds/risk.md) |
| `"risk-reserve"` | a reserve covers the expected cost of the risks of a project | [Risk reserve certificates](kinds/risk-reserve.md) |
| `"single-points"` | names every single point of failure in a network, exactly | [Single-point certificates](kinds/single-points.md) |
| `"spanner-swing"` | an open-end spanner can swing around each bolt without touching anything | [Spanner-swing certificates](kinds/spanner-swing.md) |
| `"spares"` | the stocks of spare parts last a period, with the chance asked for | [Spares certificates](kinds/spares.md) |
| `"testability"` | every fault is seen by at least one test | [Testability certificates](kinds/testability.md) |
| `"tool-room"` | a tool fits over each bolt: no obstacle in the way, enough height | [Tool-room certificates](kinds/tool-room.md) |
| `"trace-matrix"` | the items of a life cycle (requirements, design, code, tests) are traced in both directions: nothing is untraced, except what is declared | [Trace matrix certificates](kinds/trace-matrix.md) |
| `"trade-off"` | no option beats the chosen one on every point | [Trade-off certificates](kinds/trade-off.md) |
| `"uncertainty-budget"` | the uncertainty of a measurement is within what it needs | [Uncertainty-budget certificates](kinds/uncertainty-budget.md) |

### Environmental biotechnology

| `kind` | Claim | Page |
|---|---|---|
| `"biofilter-load"` | a biofilter gives at least a residence time and receives at most a mass loading | [Biofilter loading certificates](kinds/biofilter-load.md) |
| `"biogas"` | a digester feed gives at least the energy needed | [Biogas certificates](kinds/biogas.md) |
| `"chemostat-biomass"` | a continuous culture keeps at least a biomass at steady state instead of washing out | [Chemostat biomass certificates](kinds/chemostat-biomass.md) |
| `"compost"` | the C:N ratio of a compost mix lies in a target range | [Compost certificates](kinds/compost.md) |
| `"detection-limit"` | a sensor or an assay detects a concentration: its signal is at least the blank plus `k` standard deviations | [Detection limit certificates](kinds/detection-limit.md) |
| `"lagoon-outflow"` | a well-mixed lagoon brings a pollutant down to a target, for a detention time and any longer one | [Treatment lagoon certificates](kinds/lagoon-outflow.md) |
| `"langmuir-uptake"` | a biosorbent holds at least an uptake at a concentration and above, never more than its capacity | [Biosorption uptake certificates](kinds/langmuir-uptake.md) |
| `"light-depth"` | enough light reaches a depth in a pond, a lake or a photobioreactor, and every shallower depth | [Light at depth certificates](kinds/light-depth.md) |
| `"particle-diffusion"` | a nanoparticle diffuses at least at a rate in a liquid, and so does any smaller one | [Nanoparticle diffusion certificates](kinds/particle-diffusion.md) |
| `"pest-balance"` | a natural enemy holds a pest at most at a level at the balance point, and so does any enemy converting prey better | [Biological control balance certificates](kinds/pest-balance.md) |
| `"remediation"` | a decaying pollutant falls below a target by a given time | [Remediation certificates](kinds/remediation.md) |
| `"screening-hits"` | screening independent samples finds at least one hit with at least a chance, and so does screening more | [Screening hit certificates](kinds/screening-hits.md) |
| `"sterile-release"` | releasing sterile males keeps the share of fertile matings at most a value, and so with a larger release | [Sterile insect release certificates](kinds/sterile-release.md) |
| `"wetland-outflow"` | a treatment wetland's outflow stays at most at a concentration, and so for a larger wetland | [Treatment wetland certificates](kinds/wetland-outflow.md) |

### Environmental engineering

| `kind` | Claim | Page |
|---|---|---|
| `"air-quality"` | a year of averages of one pollutant respects the limit values of a chosen jurisdiction | [Ambient air quality certificates](kinds/air-quality.md) |
| `"box-model"` | the air over a city stays at most at a concentration, and so with any deeper mixed layer | [Urban air box model certificates](kinds/box-model.md) |
| `"cancer-risk"` | a chronic exposure gives at most an excess lifetime cancer risk, and so at a lower concentration | [Excess cancer risk certificates](kinds/cancer-risk.md) |
| `"carbon-nitrogen"` | a blend of two compost materials has a carbon to nitrogen ratio in a range | [Compost blend ratio certificates](kinds/carbon-nitrogen.md) |
| `"drinking-water"` | a sample respects the parametric values of a chosen jurisdiction | [Drinking water certificates](kinds/drinking-water.md) |
| `"energy-payback"` | a device pays back the energy spent to make it within a time, and returns at least a multiple of it over its life | [Energy payback certificates](kinds/energy-payback.md) |
| `"fuel-co2"` | burning a mass of fuel emits at most a cap of CO₂, and so does burning less | [Fuel CO₂ cap certificates](kinds/fuel-co2.md) |
| `"hazard"` | the hazard index of several chemicals at a site is at most 1 | [Hazard certificates](kinds/hazard.md) |
| `"lake-balance"` | a well-mixed lake settles at most at a pollutant concentration, and so with faster decay | [Lake pollutant balance certificates](kinds/lake-balance.md) |
| `"landfill-life"` | a landfill lasts at least a given number of years, with a share recycled or any larger one | [Landfill life certificates](kinds/landfill-life.md) |
| `"oxygen-sag"` | the oxygen deficit of a river downstream of a discharge stays at most a value at a travel time | [River oxygen sag certificates](kinds/oxygen-sag.md) |
| `"planet-temperature"` | a planet or a surface in radiative balance is at most at a temperature, and so with any higher albedo | [Planet temperature certificates](kinds/planet-temperature.md) |
| `"plume-ground"` | the smoke of a chimney gives at most a given concentration on the ground, for an effective height and any taller one | [Chimney plume certificates](kinds/plume-ground.md) |
| `"recycling"` | several waste streams together reach a recycling target | [Recycling certificates](kinds/recycling.md) |
| `"recycling-cap"` | a mass of new material, with a share recovered each round, gives at most a total use after any number of rounds | [Recycling cap certificates](kinds/recycling-cap.md) |
| `"runoff"` | the area-weighted runoff coefficient of a site is at most a limit | [Runoff certificates](kinds/runoff.md) |

### Fluid mechanics and thermal engineering

| `kind` | Claim | Page |
|---|---|---|
| `"drag-power"` | pushing a body through a fluid at a speed takes at most a power against drag, and so at any lower speed | [Drag power certificates](kinds/drag-power.md) |
| `"heat-exchanger"` | enough heat passes between two streams, inside the range of the tests | [Heat exchanger certificates](kinds/heat-exchanger.md) |
| `"lapse-stability"` | a layer of dry air is stable: a lifted parcel is never warmer than the air around it | [Atmospheric stability certificates](kinds/lapse-stability.md) |
| `"microchannel-flow"` | a pressure difference drives at least a flow through a round microchannel | [Microchannel flow certificates](kinds/microchannel-flow.md) |
| `"pipe-insulation"` | an insulated pipe loses at most a given heat per metre | [Pipe insulation certificates](kinds/pipe-insulation.md) |
| `"pipe-loss"` | the head loss of a pipe is within a limit, inside the range of the tests | [Pipe loss certificates](kinds/pipe-loss.md) |
| `"poiseuille-flow"` | every laminar velocity profile in a round pipe with a pressure gradient carries at least a flow | [Laminar pipe flow certificates](kinds/poiseuille-flow.md) |
| `"pump"` | flow, suction and motor of a pump, inside the range of the tests | [Pump certificates](kinds/pump.md) |
| `"radiation-loss"` | a hot surface loses at most a heat flow by radiation, and so at any lower surface temperature | [Radiation loss certificates](kinds/radiation-loss.md) |
| `"reverse-osmosis"` | a membrane gives at least a water flux at an applied pressure, and so at any higher pressure | [Reverse osmosis flux certificates](kinds/reverse-osmosis.md) |
| `"settling-capture"` | a settling tank catches particles of a given size | [Settling tank capture certificates](kinds/settling-capture.md) |
| `"upwind-courant"` | a first-order upwind step of the advection equation makes no new highs or lows | [Upwind scheme step certificates](kinds/upwind-courant.md) |
| `"venturi-flow"` | a venturi or an orifice plate passes a flow between two values at a given pressure difference | [Flowmeter certificates](kinds/venturi-flow.md) |
| `"vortex-shedding"` | wind up to a given speed cannot set a cylinder into resonance by shedding vortices, with a margin on the frequency | [Vortex shedding certificates](kinds/vortex-shedding.md) |

### Geomatic engineering

| `kind` | Claim | Page |
|---|---|---|
| `"clock-bias"` | the clock error of a satellite receiver, from a pseudorange to a known distance, is at most a value | [Receiver clock bias certificates](kinds/clock-bias.md) |
| `"contour"` | the height of a point between two surveyed points is the interpolated one | [Contour certificates](kinds/contour.md) |
| `"curvature-correction"` | the curvature and refraction correction of a level sight is at most a value, and so for any shorter sight | [Levelling curvature correction certificates](kinds/curvature-correction.md) |
| `"distance-network"` | the distances between points that stand near drawing positions and are joined by measured distances lie within stated limits, or no such positions exist | [Distance network certificates](kinds/distance-network.md) |
| `"ground-sample"` | an aerial camera at a height sees the ground with pixels at most a given size, and at any lower height | [Ground sample distance certificates](kinds/ground-sample.md) |
| `"helmert-fit"` | a plane Helmert transformation maps every control point within a tolerance of its known coordinates | [Helmert transformation certificates](kinds/helmert-fit.md) |
| `"horizon-range"` | a point at a distance is within the geometric horizon from a height, and so from any higher eye | [Horizon distance certificates](kinds/horizon-range.md) |
| `"levelling-loop"` | a loop of levelling closes within `c √L`, the tolerance of a specification | [Levelling loop certificates](kinds/levelling-loop.md) |
| `"map-area"` | a rectangle measured on a map at a scale covers a ground area within a range | [Map area certificates](kinds/map-area.md) |
| `"mercator-scale"` | the Mercator scale factor at a latitude lies between 1 and a value | [Mercator scale factor certificates](kinds/mercator-scale.md) |
| `"parcel-area"` | the area of a land parcel is exactly the one claimed | [Parcel area certificates](kinds/parcel-area.md) |
| `"photo-overlap"` | aerial photographs overlap forward by at least a share, and so when flown higher | [Aerial photo overlap certificates](kinds/photo-overlap.md) |
| `"slope-reduction"` | a slope distance with a height difference reduces to a horizontal distance within a range | [Slope distance reduction certificates](kinds/slope-reduction.md) |
| `"traverse"` | the corrected legs of a traverse follow the Bowditch rule, so the traverse closes | [Traverse certificates](kinds/traverse.md) |
| `"trilateration"` | a point is fixed by its distances to three stations not in line: it has the squared distances given and no other point has them | [Trilateration certificates](kinds/trilateration.md) |

### Industrial biotechnology

| `kind` | Claim | Page |
|---|---|---|
| `"aeration"` | a tank supplies enough oxygen to its microbes | [Aeration certificates](kinds/aeration.md) |
| `"binding-fraction"` | at least a share of the sites of an affinity biosensor is bound at a concentration, and at every higher one | [Binding fraction certificates](kinds/binding-fraction.md) |
| `"column-capacity"` | a chromatography column binds the product of one cycle, and so does any larger column | [Chromatography column capacity certificates](kinds/column-capacity.md) |
| `"diafiltration"` | washing with a number of diavolumes leaves at most a concentration of a small solute, and so with more | [Diafiltration certificates](kinds/diafiltration.md) |
| `"downstream-recovery"` | a train of purification steps keeps at least a given share of the product | [Downstream recovery certificates](kinds/downstream-recovery.md) |
| `"drug-loading"` | nanocarriers hold at least a share of drug by mass, and so with any more drug loaded | [Drug loading certificates](kinds/drug-loading.md) |
| `"enzyme-activity"` | an enzyme keeps at least an activity after a time and at every earlier time | [Enzyme stability certificates](kinds/enzyme-activity.md) |
| `"enzyme-rate"` | an enzyme reaction runs at least at a given rate at a substrate concentration, and every higher one | [Enzyme rate certificates](kinds/enzyme-rate.md) |
| `"fermenter-productivity"` | a batch fermenter makes at least a given product per time, counting the turnaround, and so with any shorter turnaround | [Fermenter productivity certificates](kinds/fermenter-productivity.md) |
| `"monod-growth"` | microbes grow at least at a specific rate at a substrate concentration, and at every higher one | [Monod growth certificates](kinds/monod-growth.md) |
| `"pcr"` | a PCR run gives at least a target number of copies | [PCR certificates](kinds/pcr.md) |
| `"sterilization"` | a number of decimal reductions leaves at most a target number of survivors | [Sterilization certificates](kinds/sterilization.md) |
| `"sustainable-harvest"` | a steady harvest from a population with logistic growth is at most its largest growth, reached at half the capacity | [Sustainable harvest certificates](kinds/sustainable-harvest.md) |
| `"yield-balance"` | a culture can reach a biomass from its substrate, and no culture with substrate left gives more | [Biomass yield certificates](kinds/yield-balance.md) |

### Manufacturing engineering

| `kind` | Claim | Page |
|---|---|---|
| `"box-stack"` | a stack of boxes can stand: the bottom box carries the others within its compression strength and a safety factor | [Box stacking certificates](kinds/box-stack.md) |
| `"build-time"` | printing a part layer by layer takes at most a time, and the layers cover the part | [Additive build time certificates](kinds/build-time.md) |
| `"casting-riser"` | a riser freezes after the casting it feeds, with a margin on the moduli | [Casting riser certificates](kinds/casting-riser.md) |
| `"cnc-program"` | a milling program stays in the travel of the machine, within its limits, and clear of every obstacle, at every point of every move | [CNC program certificates](kinds/cnc-program.md) |
| `"dimension-chain"` | the dimensions of a drawing fix every feature, and never one twice | [Dimension-chain certificates](kinds/dimension-chain.md) |
| `"equipment-effectiveness"` | a machine's overall equipment effectiveness is at least a value | [Overall equipment effectiveness certificates](kinds/equipment-effectiveness.md) |
| `"feature-control"` | every GD&T feature control frame of a drawing obeys the rule set given | [Feature-control certificates](kinds/feature-control.md) |
| `"gauge-temperature"` | measuring a part away from the reference temperature reads within a tolerance of its length | [Measurement temperature error certificates](kinds/gauge-temperature.md) |
| `"lithography-resolution"` | an exposure tool prints a feature size with at least a depth of focus, and so does any shorter wavelength | [Lithography resolution certificates](kinds/lithography-resolution.md) |
| `"machines"` | each part is within what its machine can do | [Machine certificates](kinds/machines.md) |
| `"machining-cost"` | cutting at a speed costs at most an amount per part, and so does the best speed | [Machining cost certificates](kinds/machining-cost.md) |
| `"mold-part"` | the surface of a part, as a triangle mesh, is closed and oriented, and every face is on the right side of the plane of parting, faces the way of its half of a two-part mould and is drafted by at least the stated angle | [Moulded part certificates](kinds/mold-part.md) |
| `"order-cost"` | ordering a quantity at a time costs at most an amount per year in ordering and holding | [Order quantity cost certificates](kinds/order-cost.md) |
| `"print-program"` | a program for a filament printer stays in the build volume and within the limits of feed, flow of plastic and temperature, and the filament moves only with the nozzle hot, at every point of every move | [3D printing program certificates](kinds/print-program.md) |
| `"queue"` | a waiting line with few places loses few customers | [Queue certificates](kinds/queue.md) |
| `"sampling"` | both risks of a sampling plan are small | [Sampling certificates](kinds/sampling.md) |
| `"schedule"` | a plan is possible and no plan is shorter | [Schedule certificates](kinds/schedule.md) |

### Maritime engineering

| `kind` | Claim | Page |
|---|---|---|
| `"ballast-capacity"` | the ballast tanks of a submersible can make it hang still under water, and need no more in less dense water | [Submersible ballast certificates](kinds/ballast-capacity.md) |
| `"brake-power"` | the installed engine power covers the power needed to push a ship at a speed | [Ship brake power certificates](kinds/brake-power.md) |
| `"deadweight"` | a cargo fits within the deadweight of a ship | [Deadweight certificates](kinds/deadweight.md) |
| `"dive-depth"` | a pressure hull at a depth carries at most its allowable pressure, and so at any shallower depth | [Diving depth certificates](kinds/dive-depth.md) |
| `"draught"` | a ship stays within its largest draught in less dense water | [Draught certificates](kinds/draught.md) |
| `"floating"` | a box-shaped barge comes back after a tilt | [Floating certificates](kinds/floating.md) |
| `"fuel-range"` | a ship goes at least a distance on its fuel, and so with any lower consumption | [Fuel range certificates](kinds/fuel-range.md) |
| `"hover-cushion"` | the air cushion of a hovercraft needs at most a pressure to carry a weight, and so does any larger cushion | [Hovercraft cushion certificates](kinds/hover-cushion.md) |
| `"hull-girder"` | in every load case, the bending stress of a ship's hull stays at most the allowed stress | [Hull girder certificates](kinds/hull-girder.md) |
| `"mooring-wind"` | wind pushes a moored ship with at most a force, and so in any lighter wind | [Mooring wind load certificates](kinds/mooring-wind.md) |
| `"passage-time"` | a ship covers a distance within a time with a current along its track, and so at any higher speed | [Passage time certificates](kinds/passage-time.md) |
| `"trim-change"` | loading, unloading or moving weights changes the trim of a ship by at most a given amount | [Trim certificates](kinds/trim-change.md) |
| `"voyage-fuel"` | a ship has enough fuel for a voyage at a given speed, and at any lower one (cube law) | [Voyage fuel certificates](kinds/voyage-fuel.md) |
| `"wave-speed"` | deep-water waves of a wave number travel at a speed in a range | [Deep-water wave speed certificates](kinds/wave-speed.md) |

### Materials engineering

| `kind` | Claim | Page |
|---|---|---|
| `"carrier-density"` | every equilibrium of a doped semiconductor has at least a density of electrons | [Doped semiconductor carrier certificates](kinds/carrier-density.md) |
| `"composite-modulus"` | the Reuss estimate of a composite's modulus is at least a value (and the Voigt estimate at most another) | [Composite stiffness certificates](kinds/composite-modulus.md) |
| `"crack"` | a crack is too small to grow suddenly (fracture mechanics) | [Crack certificates](kinds/crack.md) |
| `"crack-growth"` | a crack that grows by Paris' law does not pass a critical size within a number of cycles, for every value of the inputs in their ranges | [Crack growth certificates](kinds/crack-growth.md) |
| `"creep-strain"` | a plastic part under a constant stress creeps at most to a given strain by a given time (Kelvin–Voigt) | [Creep certificates](kinds/creep-strain.md) |
| `"elastic-strain"` | a linear elastic material under three principal stresses strains at most a value in each direction, and stores no negative energy | [Elastic strain certificates](kinds/elastic-strain.md) |
| `"fatigue"` | the damage of repeated loads is within a limit, inside the range of the tests | [Fatigue certificates](kinds/fatigue.md) |
| `"fatigue-history"` | the fatigue damage of an irregular load history, by the rainflow count and Miner's rule, is within a limit, for every stress per unit of load in a range | [Fatigue history certificates](kinds/fatigue-history.md) |
| `"hall-petch"` | a metal with a grain size yields at least at a stress, and so does any finer-grained one | [Hall–Petch yield strength certificates](kinds/hall-petch.md) |
| `"laminate"` | no ply of a composite laminate fails at any height, for every combination of forces and moments in their ranges (classical laminate theory) | [Laminate certificates](kinds/laminate.md) |
| `"lattice-match"` | an alloy of two compound semiconductors with a composition matches the lattice of the substrate within a tolerance | [Lattice match certificates](kinds/lattice-match.md) |
| `"piezo-stroke"` | a stack of piezoelectric layers moves at least a distance at a voltage, and so does any stack with more layers | [Piezoelectric stack certificates](kinds/piezo-stroke.md) |
| `"space-charge"` | a film carries at least a current density when the current is limited by its own space charge | [Space-charge-limited current certificates](kinds/space-charge.md) |
| `"stretch-resistance"` | a stretchable conductor keeps its resistance at most a limit for every stretch up to a ratio | [Stretchable conductor certificates](kinds/stretch-resistance.md) |
| `"thermal-shock"` | a restrained plate survives a sudden temperature change | [Thermal shock certificates](kinds/thermal-shock.md) |
| `"weibull-survival"` | a brittle part under a uniform stress holds with at least a given chance (Weibull) | [Brittle part survival certificates](kinds/weibull-survival.md) |
| `"wood-shrinkage"` | a piece of wood drying from one moisture content to another shrinks at most by an amount, and so with any less drying | [Wood shrinkage certificates](kinds/wood-shrinkage.md) |

### Mechanical engineering

| `kind` | Claim | Page |
|---|---|---|
| `"bearing"` | a rolling bearing survives its mix of loads | [Bearing certificates](kinds/bearing.md) |
| `"betz-limit"` | a power claimed for a wind rotor is not above the Betz limit | [Wind turbine power plausibility certificates](kinds/betz-limit.md) |
| `"bolts"` | standard bolts, named as sold (M12, class 8.8), hold a pull | [Bolt certificates](kinds/bolts.md) |
| `"critical-speeds"` | a rotor has no critical speed in a range, or all its critical speeds are located | [Critical-speeds certificates](kinds/critical-speeds.md) |
| `"fit"` | a hole-and-shaft fit (`H7/g6`) gives the gap or overlap the design needs | [Fit certificates](kinds/fit.md) |
| `"forced-vibration"` | the steady-state response to a harmonic load stays within amplitude limits | [Forced-vibration certificates](kinds/forced-vibration.md) |
| `"frequency-response"` | vibrations stay within limits at every frequency of a band, not only at sampled ones | [Frequency-response certificates](kinds/frequency-response.md) |
| `"friction-contact"` | contact forces with dry friction can balance rigid bodies under every load in a range, or no such forces exist; force closure of a grasp or a fixture | [Contact with dry friction certificates](kinds/friction-contact.md) |
| `"joint-group"` | a group of bolts or welds carries its load (no standard is checked) | [Joint group certificates](kinds/joint-group.md) |
| `"linkage"` | a planar mechanism turns without blocking, and keeps its limits at every angle of the crank | [Linkage certificates](kinds/linkage.md) |
| `"linkage-forces"` | the pin forces and the motor torque of a planar mechanism stay within limits at every angle | [Linkage-forces certificates](kinds/linkage-forces.md) |
| `"noise-dose"` | a worker's day respects the permissible noise exposure of a chosen country | [Occupational noise dose certificates](kinds/noise-dose.md) |
| `"rankine-cycle"` | a steam cycle gives at least a net power and an efficiency, with the water and steam values of IAPWS-IF97, and its turbine and pump obey the second law | [Steam cycle certificates](kinds/rankine-cycle.md) |
| `"shaft-strength"` | the von Mises stress of a round shaft under bending, torsion and axial force is within the allowed stress at every point of every section listed | [Shaft strength certificates](kinds/shaft-strength.md) |
| `"spring"` | the stress of a coil spring is allowed and its coils do not touch | [Spring certificates](kinds/spring.md) |
| `"static-equilibrium"` | applied loads and reactions balance (3D, within tolerances) | [Static-equilibrium certificates](kinds/static-equilibrium.md) |
| `"stress-field"` | the stresses of a finite element result meet a strength criterion at every point, for every combination of the load cases' factors in their ranges | [Stress field certificates](kinds/stress-field.md) |
| `"tools"` | a toolkit turns every fastener, with few different tools | [Toolkit certificates](kinds/tools.md) |
| `"vessel"` | the wall of a thin tank or pipe is thick enough for its pressure | [Vessel certificates](kinds/vessel.md) |
| `"vibration-decay"` | every free vibration decays at least like `e^{−αt}` | [Vibration-decay certificates](kinds/vibration-decay.md) |
| `"vibration-frequency"` | every natural frequency is at least a bound | [Natural-frequency certificates](kinds/vibration-frequency.md) |

### Nanotechnology

| `kind` | Claim | Page |
|---|---|---|
| `"ald"` | enough deposition cycles to reach a film thickness | [ALD certificates](kinds/ald.md) |
| `"box-gap"` | an electron confined in a box has at least a gap between two neighbouring levels, and so does any smaller box | [Quantum confinement gap certificates](kinds/box-gap.md) |
| `"bragg"` | every layer of a mirror is a quarter-wave layer | [Bragg mirror certificates](kinds/bragg.md) |
| `"cantilever-frequency"` | a beam fixed at one end (an AFM tip, a MEMS resonator) vibrates at least at a given frequency | [Cantilever frequency certificates](kinds/cantilever-frequency.md) |
| `"chip-yield"` | at least a given share of the dies on a wafer are free of defects, for a die and any smaller one | [Chip yield certificates](kinds/chip-yield.md) |
| `"confinement-energy"` | a level of a particle in a box is at most an energy, and so in any wider box | [Confinement energy certificates](kinds/confinement-energy.md) |
| `"coulomb-blockade"` | an island's charging energy is at least a multiple of the thermal energy, and so for any smaller island | [Coulomb blockade certificates](kinds/coulomb-blockade.md) |
| `"crystal-size"` | the crystallites of a sample are at most a size, from the width of an X-ray peak, and so are those giving any broader peak | [Crystallite size certificates](kinds/crystal-size.md) |
| `"film-thickness"` | a film grown at a rate for a time has a thickness in a range | [Deposited film thickness certificates](kinds/film-thickness.md) |
| `"landauer"` | a nanoscale conductor conducts at least a required conductance | [Landauer certificates](kinds/landauer.md) |
| `"laplace-pressure"` | the pressure inside a droplet or bubble exceeds the outside by at most a value, and so for any larger one | [Laplace pressure certificates](kinds/laplace-pressure.md) |
| `"mass-sensor"` | the mass added on a resonator, read from its frequency before and after, is between two values | [Resonant mass sensor certificates](kinds/mass-sensor.md) |
| `"specific-surface"` | spherical particles have at least a surface per mass, and so do any smaller ones | [Specific surface area certificates](kinds/specific-surface.md) |
| `"tunnel-current"` | the current across a gap is at most a value, and so across any wider gap | [Tunnel current certificates](kinds/tunnel-current.md) |

### Other engineering

| `kind` | Claim | Page |
|---|---|---|
| `"calibration-line"` | a sensor calibrated at two points reports values within a range for every raw reading in a span | [Two-point calibration certificates](kinds/calibration-line.md) |
| `"chute-slide"` | bulk material slides down a chute with at least an acceleration | [Chute sliding certificates](kinds/chute-slide.md) |
| `"conveyor"` | a belt conveyor carries at least the required mass flow | [Conveyor certificates](kinds/conveyor.md) |
| `"drawbar-power"` | a tractor engine can sustain a drawbar pull at a speed | [Drawbar power certificates](kinds/drawbar-power.md) |
| `"drying-water"` | drying a batch from one moisture content to another removes at most a given mass of water | [Drying certificates](kinds/drying-water.md) |
| `"field-capacity"` | a farm machine covers at least an area per hour, and so at any higher speed | [Field capacity certificates](kinds/field-capacity.md) |
| `"froude-model"` | a scale model runs at the speed that keeps the Froude number of the full-size flow | [Froude scale model certificates](kinds/froude-model.md) |
| `"instrument-lag"` | a first-order instrument reads within a tolerance of a steady value after a waiting time, and at every later time | [Instrument lag certificates](kinds/instrument-lag.md) |
| `"irrigation"` | the water applied plus the rain covers the need of a crop | [Irrigation certificates](kinds/irrigation.md) |
| `"packing-density"` | a packed bed of a porosity has a bulk density and a void ratio in ranges | [Packing density certificates](kinds/packing-density.md) |
| `"rtd-temperature"` | a resistance thermometer reading a resistance is at least at a temperature, and so at any higher reading | [Resistance thermometer certificates](kinds/rtd-temperature.md) |
| `"silo-pressure"` | the pressure of a stored material in a silo stays at most a given value down to a depth | [Silo pressure certificates](kinds/silo-pressure.md) |
| `"sprayer"` | a sprayer applies no more than the largest rate allowed | [Sprayer certificates](kinds/sprayer.md) |
| `"strain-gauge"` | a gauge's resistance change gives a strain, and that strain gives back the change | [Strain gauge certificates](kinds/strain-gauge.md) |
| `"wheatstone-bridge"` | the output of a Wheatstone bridge is between two values | [Wheatstone bridge certificates](kinds/wheatstone-bridge.md) |

### Resources engineering and extractive metallurgy

| `kind` | Claim | Page |
|---|---|---|
| `"containment"` | the pressure stays within the design one, inside the range of the tests | [Containment certificates](kinds/containment.md) |
| `"core-cooling"` | accident results respect the criteria of a country | [Core cooling certificates](kinds/core-cooling.md) |
| `"cutoff-grade"` | rock of a grade pays for its processing, and so at any higher metal price | [Cut-off grade certificates](kinds/cutoff-grade.md) |
| `"dry-slope"` | a long dry cohesionless slope stands with a safety factor of at least 1 | [Dry infinite slope certificates](kinds/dry-slope.md) |
| `"electrowinning-mass"` | a current plates at least a mass of metal in a time | [Electrowinning certificates](kinds/electrowinning-mass.md) |
| `"k-eff-bounds"` | the multiplication factor of a discrete reactor model lies in a bracket | [Multiplication factor certificates](kinds/k-eff-bounds.md) |
| `"k-eff-validation"` | a calculation is subcritical, inside the range of its benchmarks | [Validation certificates](kinds/k-eff-validation.md) |
| `"main-circuit"` | a main circuit in service respects the rule of a country | [Pressure equipment certificates](kinds/nuclear-steel.md) |
| `"nuclear-steel"` | a steel respects the rule of a country | [Pressure equipment certificates](kinds/nuclear-steel.md) |
| `"oxide-reduction"` | a reduction reaction can run at a temperature and at any higher one | [Oxide reduction certificates](kinds/oxide-reduction.md) |
| `"radioactive-decay"` | after a wait, radioactive substances are below a limit | [Radioactive-decay certificates](kinds/radioactive-decay.md) |
| `"steam-generator"` | enough heat is transferred, inside the range of the tests | [Steam generator certificates](kinds/steam-generator.md) |
| `"wash-stages"` | washing solids a number of times leaves at most a share of the solution, and so with more water per wash | [Washing stage certificates](kinds/wash-stages.md) |
| `"worker-dose"` | monthly doses respect the limits for workers of a chosen country | [Worker dose certificates](kinds/worker-dose.md) |

A certificate without `kind` is a `truss-equilibrium` one. Any other `kind` is rejected.

<!-- kinds:end -->
