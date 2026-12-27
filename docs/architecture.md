# Architecture

## Dependency graph

Module paths below are relative to `Englib/`; see
[organization.md](organization.md) for the layout and its rules.

```
Core (foundations)
  Compliance (Init)   Units (Physlib)   Bounds   Graph (Init) ── FlowNetwork   Potential   Saturation   Reliability   Water (IAPWS-IF97) ── WetSteam ── SteamBalance ── SteamEntropy (+ LogBounds)
  QuadForm ── QuadForm.Deriv
  Dynamics: StateSpace ── Stability ── Lyapunov.{Discrete, Continuous, Disturbance, Switched} ── MatrixExp
                │                │                              │
Domains (groups of ANZSRC 2020; each imports Core and its own modules only)
  One folder per group: see classification.md for every model.

Cert (mirrors the tree above)
  Basic ── Core.Dynamics.Lyapunov, Civil.Truss.{Equilibrium, Design, Stability},
           Civil.Beam.Design, Civil.Frame.Equilibrium, Civil.Frame.Space, Materials.Fatigue,
           Civil.Hydraulic.PipeNetwork, Electrical.Power.DCPowerFlow,
           Electrical.Circuits.Network,
           Mechanical.Statics.Equilibrium, Mechanical.Vibration.{Frequency, Forced, Decay},
           Mechanical.Fluid.{Pump, Turbulent}, Chemical.Flash, Civil.Building.HeatLoss,
           Civil.Geotech.Footing, Electrical.Control.Drift, Electrical.Power.Storage, Mechanical.Thermal.HeatExchanger,
           Finance.CashFlow, Civil.Concrete.Interaction, Core.Structure.PolygonSection,
           Core.Modes.Combination, Core.FormulaCases

Cert.Check imports all Cert.* checkers; CheckCert.lean (run by scripts/englib-check) calls it.
```

The layering is checked in CI by `scripts/check_layers.py`.

`Core.Units` depends only on the dimensions of Physlib, and `Core.Graph` only on Lean core, so they build in
seconds. Other modules import the **specific** Mathlib files they need,
never `import Mathlib`.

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

```
imperative solver ──► cert.json ──► Cert.verifyJson ──► VerifiedTruss { ..., valid : sol.Valid }
                                        │                        │
                                   Except String           theorems apply
                                   diagnostics             (force_balance, ...)
```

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
