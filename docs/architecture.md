# Architecture

How Englib is built, and what you trust when you use an answer. This page is for contributors, and for users who want
to know why the answers can be relied on. [Organisation](organization.md) says where each file goes.

[The parts](#the-parts) · [What is trusted](#what-is-trusted) · [Kinds of claim](#kinds-of-claim) ·
[Design principles](#design-principles) · [Certificate flow](#certificate-flow) ·
[Build and checker](#build-and-checker)

## The parts

![The parts of Englib, and which part uses which](figures/layers.svg)

- **Core** holds what several fields share: exact ranges of formulas, linear systems, graphs, state space and stability,
  error bounds of finite elements, statistics, networks. [Methods](methods.md) says which module answers which question.
- **The fields** have one folder each (`Englib/Civil/`, `Englib/Mechanical/`, …). They use Core, and never each other.
- **Cert** reads the certificates. Its folders mirror those of the models: `Englib/Cert/Civil/Beam/Design.lean` checks with
  `Englib/Civil/Beam/Design.lean`.
- **Run** (`Englib/Run/`) reads JSON without the libraries of Lean, so that the checker stays small.
- `CheckCert.lean` is the command line of `englib-check`.

CI refuses a wrong dependency (`scripts/check_layers.py`). Modules import the **specific** Mathlib files that they need,
never `import Mathlib`. `Core.Units` needs only the dimensions of Physlib, and `Core.Graph` only the core of Lean.

## What is trusted

| | Trusted? | Why |
|---|---|---|
| your program, the solver, the Python package | no | a mistake there can only cause a refusal |
| the theorems of Englib | no | Lean verifies them; CI allows only the three standard axioms, and other proof checkers check them again each week |
| **Lean's kernel** | yes | a small program that verifies every proof |
| **the statements** | yes | a theorem proves what it says: read it, and its limits in the text above it |
| **the way from the file to the objects of Lean**, the compiler of Lean and your system | yes | they run the checker |
| **the model and its numbers** | yes | only you can know if they fit the real thing |

A theorem can also be checked without the compiler of Lean, for one design: see [certificate flow](#certificate-flow).
The [disclaimer](../DISCLAIMER.md) says what no proof covers. For use in a safety process with standards that ask for an assessment of tools, see
[using englib-check as a verification tool](qualification.md).

## Kinds of claim

Engineering builds on mathematics and physics but is not reducible to them.
Englib keeps three kinds of claim apart, and never turns one into another
without a theorem:

| Claim | Example | What it rests on |
|---|---|---|
| mathematical | a balanced flow conserves mass | Lean |
| about a model | the axial force is below Euler's formula | Lean, and the model being suitable |
| compliance | the case meets clause X of law Y, edition Z | Lean, a faithful transcription, true data, evidence |

In some domains the third kind is the one that counts (`Core.Compliance`).

Parts are picked from catalogs set by standards or makers: steel profiles, screws, resistor
values (`Core.Catalog`). A catalog is versioned data with its source, like a rule. A check can
warn about a part that is not in its catalog, or refuse it in strict mode, and a fix proposes
parts that exist. Whether the catalog copy is faithful is part of the evidence: catalogs taken
from a secondary source say so.

Checks on drawings and models (the validation track: `dimension-chain`, `circuit-topology`,
`flow-network-balance`, `logic-schematic`, `logic-equivalence`, `logic-arithmetic`, `model-references`,
`feature-control`) work on
data exported from the drawing or the model, never on the drawing itself. A producer reads the
file (DXF, IFC, CSV); the checker proves things about that data only. So reading the file is
always listed under "evidence still needed". Rules from drawing standards are compliance
claims: they come as cited data, never as text copied into Englib.

## Design principles

1. **Types carry the invariants.** Node indices are `Fin n`; edges carry
   `u ≠ v`; meshes carry non-degeneracy; boundaries carry non-emptiness and
   attachment; interconnections share index types so dimensions must match.
2. **Prop for specification, Bool for checking, soundness linking them.**
   Every Bool checker (`connectedFromB`, `checkB`, `checkJson`) has a
   theorem that `true` implies the `Prop`. For finite decidable properties
   the checker *is* `decide`, so soundness is `of_decide_eq_true`.
3. **Exact first.** Equilibrium uses the force-density formulation, which
   is polynomial in the data (no square roots), so it holds over any
   commutative ring and is exactly checkable on rationals.
4. **Generic over the carrier.** `StateSpace R σ ι ο` works over any
   `CommRing` and any `Fintype` index types: `ℤ` for kernel computation,
   `ℚ` for certificates, `ℝ` for analysis (`ContLTI`).
5. **Smart constructors for external data.** `Edge.mk?`, `Mesh.mk?`,
   `Boundary.mk?` return `Option` and discharge proof fields by decision
   procedures; `Mesh.ofDecide` does the same at compile time.

## Certificate flow

![Your program calculates, Englib checks, and the model stays your task](figures/how-it-works.svg)

In Lean, a checker is a function from JSON to `Except String VerifiedTruss`, for a truss. It gives a message, or a value
that carries its own proof: the field `valid : sol.Valid`. The theorems of the model then apply to this value
(`force_balance`, …).

`englib-check` is `CheckCert.lean` compiled to one native program (`lake build englib-check`):
the code it runs imports no Mathlib and no `Lean`, so it is a few megabytes, starts in
milliseconds and reads no `.olean` file. The release archives, the `englib-check` wheels and the
container image hold it. `scripts/englib-check` runs the same code in the Lean interpreter, from a
checkout where `lake build` has been run (about a second per call, more on kinds that compute a
lot, such as `sparse-system`: a large model takes minutes there, seconds natively). CI checks
that both give the same answers on every example (`scripts/check_light.py`).

The checks that compute much (`sparse-system`) are split like the others: the computation in a
file that imports no Mathlib (`Core.Linear.SparseCheck`, read by
`Cert.Core.Linear.SparseSystemRead`), the proofs about the same functions in another
(`Core.Linear.SparseSolve`).

For a kernel-level guarantee on a specific design, state
`theorem my_design_valid : mySol.Valid := by decide +kernel` over typed data
(see the files of `Tests/`). A code generator that emits such a Lean file from
a certificate is on the roadmap.

## Build and checker

**SciLean.** Its `master` currently targets Lean `v4.28.0-rc1` and needs a
system BLAS (`libopenblas-dev`). Lean packages must share one toolchain, so
it cannot be combined with Mathlib `v4.37.1` today. The control modules use
Mathlib's `Matrix`; a bridge is planned ([roadmap](roadmap.md)).

**Module system.** Like Mathlib, every Englib file is a module (`module`, `public import`). Each
file opens `@[expose] public section`, so other files see the bodies of its definitions: `decide`
and the certificate checkers compute with them. `CheckCert.lean` is a module too (so the program
does not start all of Lean); the tests and the scripts are ordinary files, which
`allowNonModules = true` allows.

**Checkers.** The checker's code lives in `Englib/Cert/Check.lean`; `CheckCert.lean` only calls
it. Each checker module lists its own kinds and their handlers; the generated
`Englib/Cert/Registry.lean` joins them. Every checker module, and everything it imports, uses only
`Init`, `Std` and Englib modules that do the same (`docs/organization.md`, "Light checkers"); the
theorems about verified certificates that need Mathlib are in `Meaning` modules. So
`lake build englib-check` compiles only these modules to C (a few minutes) and links a program of
a few megabytes; `scripts/check_light.py` measures it. `scripts/build_checker.py` builds it with a
few kinds only ([custom builds](custom-checker.md)); `scripts/check_custom.py` checks that such a
build gives the full checker's answers.
