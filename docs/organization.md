# How Englib is organised

Englib follows the conventions of [Mathlib](https://leanprover-community.github.io/contribute/index.html):
one folder per field, small focused modules, a structured docstring at the
top of every file, a docstring on every definition, and linters that CI
enforces. This page is the map of the library and the rules for growing it.

## Layout

The library has two layers and a set of domains.

* **`Core`: foundations.** Mathematics and physics that engineering
  disciplines share: units, graphs and flows, quadratic forms, potentials,
  dynamical systems and Lyapunov theory. In the classification below
  these belong to mathematics and physics, not to an engineering group.
* **Domains: one folder per group of the *Fields of Research* (ANZSRC 2020)**, the research
  classification of Australia and New Zealand. Its groups are divided into fields, and every model
  has one. See [classification.md](classification.md) for the full list, with the empty fields.
* **`Cert`: certificate checkers**, in a folder tree that mirrors the
  modules they check.

Namespaces follow the objects (`Englib.Mesh`, `Englib.StateSpace`,
`Englib.LinearVibration`), not the folders, as in Mathlib: moving a file
changes its import path, never the names of its declarations.

### Domains

[classification.md](classification.md) lists every group, folder, field and model. It is made from
`classification.json` (the groups and fields) and from the `## Field` section of each model's
docstring, so a new module changes no shared file. A folder is created with its first module; no
empty placeholder files. Subfolders name topics (`Truss`, `Power`, `Vibration`).

Why this classification? We compared the ones below.

| Classification | Levels | Why (not) |
|---|---|---|
| **ANZSRC 2020, Fields of Research** | 3 | **Chosen**: made for research, covers all of engineering, fine enough, open licence (CC BY 4.0), official link to FORD |
| OECD FORD (used until 0.5.0) | 2 | too coarse: pumps, ships, robots and reactors shared one folder |
| International Patent Classification | 5 | sorts inventions, not knowledge; tens of thousands of entries |
| IEEE Taxonomy | 4 | mostly electrical; its licence forbids changed versions |
| ERC panels | 2 | sorts research proposals; few engineering entries |

Choices by Englib, where several fields are possible:

| Topic | Folder | Why |
|---|---|---|
| nuclear engineering | `Resources/Nuclear` | field 401906 of the classification, also when a reactor makes electricity |
| control and robots | `Control` | group 4007 |
| heat engines and wind turbines | `Mechanical` | field 401703 |
| flow and heat exchange | `FluidThermal` | group 4012 |
| food processing, water treatment | `Chemical` | fields 400405 and 400411 |
| planning, waiting lines, quality, dimensions on drawings | `Manufacturing` | fields 401402, 401404 and 401409 |
| economics of projects | `Finance` | group 3502 |

### Core

| Module | Contents |
|---|---|
| `Core.Units`, `Core.Bounds` | physical dimensions and units; positivity and range refinements |
| `Core.Validity`, `Core.Redundancy`, `Core.Reliability` | range of validity of a model; redundancy and single failure; probability that a system works |
| `Core.Country` | ISO 3166 country codes, jurisdictions |
| `Core.Compliance` | compliance with laws, regulations and standards |
| `Core.SinglePoint` | single points of failure in a fault tree |
| `Core.Catalog` | catalogs of standard parts: named items, version and source |
| `Core.Graph`, `Core.FlowNetwork`, `Core.FlowBalance` | finite graphs and connectivity; flows, continuity, Tellegen's theorem, walks as unit flows; balance and relief paths on P&ID and HVAC diagrams |
| `Core.VerifiedSolve`, `Core.SparseCheck`, `Core.SparseSolve`, `Core.LinearProgram`, `Core.Energy`, `Core.LimitAnalysis`, `Core.Envelope`, `Core.Interval`, `Core.Formula`, `Core.ExpBounds`, `Core.Stability`, `Core.Root`, `Core.TrigBounds`, `Core.Table`, `Core.Table2`, `Core.Curve`, `Core.Curve2`, `Core.Krawczyk`, `Core.Modes`, `Core.ModeCount`, `Core.ModeBasis`, `Core.ModeShape`, `Core.Poly2`, `Core.Hypercircle2`, `Core.PlateGoal`, `Core.Poly3`, `Core.Div3`, `Core.Hypercircle3`, `Core.DivTri`, `Core.PolyTri`, `Core.HypercircleTri`, `Core.TriCover`, `Core.TriGoal`, `Core.Poly`, `Core.Hypercircle`, `Core.FaultTree`, `Core.MeanValue`, `Core.Pin`, `Core.Derivative`, `Core.Slope`, `Core.ODE`, `Core.ODECheck`, `Core.ODEEuclid`, `Core.ODECoord`, `Core.ODEPath`, `Core.ODEMatrix` | error bounds of linear solves, also large and sparse; optimality certificates; energy theorems of structures; bounds of plastic collapse; load combinations; interval arithmetic; formulas with uncertain inputs; bounds for exp and log; buckling by the energy criterion; roots of equations; systems of equations; natural frequencies out of bands and counted; error bounds of finite elements on a bar and on a plate; polynomials in three variables and the divergence theorem on a box; error bounds of finite elements on a solid made of bricks; the divergence theorem on a triangle; error bounds of finite elements on triangle meshes; triangles that do not overlap; a range for a quantity such as an average; probability of failure (fault trees); bounds for sin, cos and π; tables; derivatives and slopes of formulas; trajectories of differential equations |
| `Core.QuadForm`, `Core.QuadForm.Deriv`, `Core.QuadForm.Convex` | quadratic forms, exact positive-semidefiniteness certificates, derivatives along trajectories, convexity of their sublevel sets |
| `Core.Potential` | potential, ranking and Lyapunov functions on any step map |
| `Core.Saturation` | saturation (hyperbolic) kinetics `a s / (K + s)`, shared by enzyme and microbial kinetics |
| `Core.Dynamics.*` | state-space systems (`StateSpace`), invariance and Lyapunov arguments (`Stability`), exact Lyapunov certificates in discrete and continuous time, under bounded disturbances, for switched systems, for uncertain parameters within bounds and polynomial Lyapunov functions for polynomial systems by sums of squares, globally or in a region of attraction, in continuous and discrete time (`Lyapunov/`), the motion of `ẋ = A x` through the matrix exponential (`MatrixExp`) |

### Where does a new module go?

1. If it is specific to one engineering field, it goes in that field's
   folder, even if it uses mathematics from `Core`. A model of a pump is
   mechanical engineering; a model of a pumping network for drinking water
   is civil (municipal) engineering.
2. If a second domain needs it, it moves to `Core` (or the shared part
   does). This is how state-space systems and Lyapunov theory came to be in
   `Core/Dynamics/`: control and vibrations both use them.
3. If it is mathematics or physics with no engineering content, it belongs
   upstream, in [Mathlib](https://github.com/leanprover-community/mathlib4) or
   [Physlib](https://github.com/leanprover-community/physlib), not here.
4. If the field is unclear, use the closest field of
   [classification.md](classification.md), and say so in the pull request.

### Themes across fields

Some subjects span several fields. They are indexes, not folders:

| Theme | Where it lives |
|---|---|
| **Energy** | `Electrical/Power` (grids; later solar PV and AC power flow), `Civil/Hydraulic` (water networks; later hydropower), `Mechanical` (heat engines, wind turbines), `Resources/Nuclear` (reactors) |
| **Dynamics and stability** | `Core/Dynamics`, `Control`, `Mechanical/Vibration` |
| **Networks** | `Core/FlowNetwork`, `Civil/Hydraulic`, `Electrical/Power` |

### Planned content

| Folder (planned) | Examples of first content |
|---|---|
| `Civil/Geotech/` | exact bearing capacity, consolidation in time |
| `Civil/Hydraulic/` | pumps and valves, pressure requirements, hydropower |
| `Electrical/Power/` | AC power flow, N−2, ramping limits |
| `Electrical/Circuits/` | transformers, diodes and transistors, circuits without resistance |
| `Mechanical/Strength/` | strain, stress in three dimensions, contact |
| `Mechanical/Wind/` | power curves, rotor loads |
| `Resources/Nuclear/` | decay chains, burnup of many nuclides, transport; benchmarks of power reactor fuel with published parameters; more countries |
| `FluidThermal/Heat/` | cycles and heat exchangers |
| `Chemical/` | heat exchange networks, packed columns |

`Core.Units` takes its dimensions from Physlib: the seven base quantities of
the International System, including current, temperature and amount.

### Dependencies

Checked in CI by `scripts/check_layers.py`:

* `Core` imports `Core` only (plus Lean core, Batteries, Mathlib and Physlib).
* A domain imports `Core` and its own modules only. Domains never import
  each other: shared material moves to `Core`.
* `Cert/<path>/` checks the modules under `<path>/`; it imports `Cert.Basic`,
  checkers of the same domain, `Core` and the domains it checks. Only
  `Cert.Check` (the command-line checker) imports every checker. Nothing
  outside `Cert` imports `Cert`. `Cert.Fields` (generated by `scripts/schemas.py`: the fields
  of each kind, the version, the function and type behind each verdict) and `Cert.Sha256` (the
  digest named by `englib-check --report`) import no other Englib module.
* Every top-level folder is `Core`, `Cert`, or the folder of a group in
  `classification.json`; every model states a field of its group (`## Field`).

Import the specific Mathlib files you need, never `import Mathlib`.

### Working in parallel: only new files, shared files generated

Separate teams (people or agents) add modules and certificate kinds without editing the same
files. A new module or kind only adds files: the module and its test file in `Tests/`, its
checker section, schema, page in `docs/kinds/`, Python module, examples and a note in
`changelog.d/`. What lists them all is generated from those files:

| Generated file | From | Script |
|---|---|---|
| `Englib.lean`, `Englib/Cert/Registry.lean` | the modules; each checker's `kinds` | `mk_all.py` |
| `docs/classification.md` | `classification.json`, each module's `## Field` | `classification.py` |
| `schemas/englib-certificate.schema.json`, `Englib/Cert/Fields.lean` | the schemas | `schemas.py` |
| `python/englib_cert/__init__.py` | each Python module's `__all__` | `py_exports.py` |
| the tables of kinds in `docs/certificate-format.md` and `docs/certificate-kinds.md` | `docs/kinds/*.md` | `kinds_index.py` |
| the tables of `docs/fields/` | each module's `## Summary` | `field_tables.py` |
| `docs/examples-by-problem.md` | each example's `Question:` and `Topic:` | `examples_index.py` |
| `CHANGELOG.md` (at a release) | `changelog.d/*.md` | `changelog.py --release` |

`README.md` and `examples/README.md` hold general text only: no entry per module, kind or
example (those live in their own files and the generated pages).

Run `python3 scripts/regen.py` after any change (CI runs it with `--check`). After a merge
conflict in a generated file, take either side and run it again: never resolve one by hand.

### Reference

Australian Bureau of Statistics and Stats NZ (2020), *Australian and New Zealand Standard Research
Classification (ANZSRC)*, Fields of Research, release of 24 October 2025, licence CC BY 4.0,
<https://www.abs.gov.au/statistics/classifications/australian-and-new-zealand-standard-research-classification-anzsrc>.
An official table links its codes to FORD (OECD, *Frascati Manual 2015*).

## Writing a module

Every file starts with the copyright header, then `module` and its imports (all `public import`),
then a module docstring with these sections (omit empty ones), then `@[expose] public section`.
Every file under `Englib/` is a module, as in Mathlib; `@[expose]` keeps the bodies of
definitions visible to `decide` and to the checkers.

```lean
/-
Copyright (c) 2026 Your Name (or your employer). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Your Name
-/
module

public import Mathlib.Data.Matrix.Basic
public import Englib.Core.Graph

/-!
# Title in plain engineering language

One or two paragraphs: the engineering problem and the model.

## Main definitions

* `Foo`: what it means for an engineer.

## Main statements

* `Foo.bar`: the result, in words.

## Implementation notes

Modelling choices, scope limits, why the definition looks the way it does.

## References

* [Author, *Title*][bibkey]   -- entries in docs/references.bib

## Tags

keyword, keyword

## Summary

- Contents: what the module holds, in a few words (its row in docs/fields/)
- Results: the key proved results, in a few words

## Field

ANZSRC 2020 `400705`   -- the module's 6-digit field (docs/classification.md); domain modules only
-/

@[expose] public section
```

Rules, all checked or reviewed:

1. **Naming** as in Mathlib: `snake_case` theorems, `UpperCamelCase` types
   and `Prop`-valued definitions (`IsMechanism`, `LoadCarrying`), and
   `lowerCamelCase` functions (`verifyStability`).
2. **A docstring on every definition and theorem**, saying in engineering
   terms what it means (Batteries' `docBlame` linter).
3. **Lines of at most 100 characters**, standard header (Mathlib's style
   linters, enabled in `lakefile.toml`).
4. **No `sorry`, `admit` or `native_decide`**; only the standard axioms
   (`scripts/CheckAxioms.lean`).
5. **`Prop` for specifications, `Bool` or `Decidable` for checking**, with a
   soundness theorem linking them.
6. **Scope in the docstring**: say what the model does *not* cover (see
   [DISCLAIMER.md](../DISCLAIMER.md)). Engineering can bite.

## Documentation map

| Document | For |
|---|---|
| [README](../README.md) | overview, daily use, one link per field, quick start |
| [`docs/fields/`](fields/core.md) | one page per field: its modules and what they prove |
| [beginner's guide](beginners-guide.md) | add your own work, from zero |
| [tutorial](tutorial.md) | first steps with the library |
| [certificate format](certificate-format.md) | writing a certificate producer in any language |
| [architecture](architecture.md) | dependency graph and design principles |
| this page | layout and conventions for contributors |
| [roadmap](roadmap.md), [state of the art](state-of-the-art.md) | where the project is going and why |
| [references.bib](references.bib) | bibliography of the library and of the paper |
| module docstrings | the authoritative description of each module, browsable in the [API reference](https://englib-community.github.io/Englib/docs/) |

The website (<https://englib-community.github.io/Englib/>) is built from these
files by `scripts/build_site.py` and the `Docs` workflow, which also runs
doc-gen4 on every push to `main`.
