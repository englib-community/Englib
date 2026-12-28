# How Englib is organised

Englib follows the conventions of [Mathlib](https://leanprover-community.github.io/contribute/index.html):
one folder per field, small focused modules, a structured docstring at the
top of every file, a docstring on every definition, and linters that CI
enforces. This page is the map of the library and the rules for growing it.

For your first contribution, read the [beginner's guide](beginners-guide.md); come back here for step 4.

[Layout](#layout) · [Where does a new module go?](#where-does-a-new-module-go) · [Dependencies](#dependencies) ·
[Working in parallel](#working-in-parallel-only-new-files-shared-files-generated) ·
[Light checkers](#light-checkers-definitions-apart-from-theorems) · [Writing a module](#writing-a-module) ·
[Documentation map](#documentation-map)

## Layout

![The parts of Englib, and which part uses which](figures/layers.svg)

The library has three layers and a set of domains.

* **`Core`: foundations.** Mathematics and physics that engineering
  disciplines share: units, graphs and flows, quadratic forms, potentials,
  dynamical systems and Lyapunov theory. In the classification below
  these belong to mathematics and physics, not to an engineering group.
* **Domains: one folder per group of the *Fields of Research* (ANZSRC 2020)**, the research
  classification of Australia and New Zealand. Its groups are divided into fields, and every model
  has one. See [classification.md](classification.md) for the full list, with the empty fields.
* **`Cert`: certificate checkers**, in a folder tree that mirrors the
  modules they check.
* **`Run`: what the checker needs to run, without Mathlib**: JSON (`Run.Json`, a copy of Lean's
  that imports no `Lean`, with the same behaviour and messages) and its `deriving` handlers
  (`Run.Deriving`, imported with `meta import`).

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

One file per foundation, grouped by method. Each module's row is in the generated
[Core table](fields/core.md); [methods.md](methods.md) says which one to build on for a question.

| Folder | Contents |
|---|---|
| `Core/` (top level) | units, positivity, validity ranges, countries, compliance, catalogs, graphs, interval arithmetic, tolerances, and the base file of each folder below (`Core/Formula.lean` for `Core/Formula/`, …) |
| `Core/Formula/` | formulas with uncertain inputs: derivatives, slopes, mean-value ranges, case tables |
| `Core/Elementary/` | exact bounds of `exp`, `log`, `sin`, `cos`, `π` |
| `Core/Equations/` | roots of one equation, systems of equations (Krawczyk) |
| `Core/Linear/` | error bounds of linear solves, also large and sparse; linear programs |
| `Core/Table/` | tables and charts read by interpolation |
| `Core/Poly/` | polynomials in one, two, three or any number of variables, and on triangles |
| `Core/FiniteElement/` | error bounds of finite elements on bars, plates, bricks and triangle meshes; divergence theorems |
| `Core/ODE/` | trajectories of differential equations |
| `Core/QuadForm/`, `Core/Dynamics/` | quadratic forms; state space, Lyapunov certificates, controllability, potentials |
| `Core/Modes/` | natural frequencies: bands, counts, shapes, modal combination |
| `Core/Structure/` | energy theorems, stability under load, plastic collapse, load combinations, cross-sections |
| `Core/FlowNetwork/` | flows on graphs, balance on diagrams |
| `Core/Reliability/` | fault trees, single points of failure, redundancy |
| `Core/Water/` | water and steam, boilers and turbines |

A new Core module goes in the folder of its method; a new folder needs a base file of the same
name.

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

* `Run` imports `Run` only (and only `Init` and `Std`), and any module may import it.
* `Core` imports `Core` only (plus Lean core, Batteries, Mathlib and Physlib).
* A domain imports `Core` and its own modules only. Domains never import
  each other: shared material moves to `Core`.
* `Cert/<path>/` checks the modules under `<path>/`; it imports `Cert.Basic`,
  checkers of the same domain or of `Cert/Core/`, `Core` and the domains it checks. Only
  `Cert.Check` (the command-line checker), `Cert.Driver` and the registry import every
  checker. Nothing
  outside `Cert` imports `Cert`. `Cert.Fields` (generated by `scripts/schemas.py`: the fields
  of each kind, the version, the function and type behind each verdict) and `Cert.Sha256` (the
  digest named by `englib-check --report`) import no other Englib module.
* `Cert.Basic`, `Cert.Driver`, `Cert.Registry`, `Cert.Check` and `Run` (but `Run.Deriving`) are
  light.
* Every top-level folder is `Core`, `Cert`, `Run`, or the folder of a group in
  `classification.json`; every model states a field of its group (`## Field`).

Import the specific Mathlib files you need, never `import Mathlib`.

### Working in parallel: only new files, shared files generated

Separate teams (people or agents) add modules and certificate kinds without editing the same
files. A new module or kind only adds files: the module and its test file in `Tests/`, its
checker section, schema, page in `docs/kinds/`, Python module, examples and a note in
`changelog.d/`. `python3 scripts/new_kind.py OLD-KIND NEW-KIND Field.Module` writes the files of
a new kind as a copy of an existing one, ready to edit. What lists them all is generated from
those files:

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

### Light checkers: definitions apart from theorems

The checker must stay small and fast (a few megabytes, not a hundred): the code it runs imports
only `Init`, `Std` and Englib modules that do the same (*light* modules, `scripts/light.py`).
Mathlib is for proofs. So a model whose checker computes something is split:

* `Model/Defs.lean`: the definitions the checker runs, over `Rat`, `Int` and `Nat` (no `ℚ`
  notation, no `Finset` sums, no `Real`), with their `Decidable` checks. When the model is stated
  over any field or with Mathlib's sums, `Defs` holds versions over `Rat` (`damageQ`, `CheckQ`)
  and the model proves them equal to its own (`damageQ_eq`, `checkQ_iff`).
* `Model.lean`: imports its `Defs` and holds the theorems, with Mathlib.
* `Cert/.../Checker.lean`: light; its `Verified…` structure carries proofs about the `Defs`.
* `Cert/.../Checker/Meaning.lean`: the theorems about verified certificates that need Mathlib (what
  a verified one means for the model, over `ℝ`).

Every checker is light, so `englib-check` (`CheckCert.lean`, `Cert.Check`, `Cert.Registry`) is a
program of a few megabytes; `scripts/check_layers.py` refuses a run-time module that imports
Mathlib, and CI checks that the program has no Mathlib code and gives the interpreter's answers
(`scripts/check_light.py`).

A table that a checker reads (a catalog, a law's coefficients) is computed when the program starts,
even if no certificate needs it, because Lean initialises every constant that has no argument.
When that takes more than a few microseconds, write `@[macro_inline] def table : ... := ...`: the
compiler then puts the table where it is used and computes it once, on first use. Proofs see the
same definition.

`scripts/lightify.py CHECKER...` does the split as far as it goes alone, and Lean decides: a
definition that does not compile without Mathlib stays in the model, a checker theorem that does
not moves to `Meaning`. A definition over any field gets a copy over `Rat` (`∑` as a sum of
`List.ofFn`, `⌊x⌋`, `⌈x⌉`, `|x|` in core Lean's words) and a theorem `xQ_eq` proving them equal,
so a copy that says something else fails to build. A checker it cannot make light is left as it
was, with the reason; those are done by hand. A checker that only uses a model over `ℝ` in its
theorems stops importing it (they move to `Meaning`); a theorem that reads a field stated with a
copy restates it with the model's names first (`simp only [xQ_eq]`). Matrices use `Core.MatQ`
(functions over `Rat`, the same type as Mathlib's `Matrix`, with each operation proved equal to
Mathlib's; `MatQ.memo` stores a product read many times). Factorials and `round` become
`Englib.fact` and `Englib.roundQ` (`Core.Elementary.Factorial`, `Core.Elementary.Round`). A
module that cannot be split is replaced, in the imports of light code, by the light modules
below it. `--model` splits a module alone (`Core` ones too); `scripts/wrap_lean.py` wraps the
lines it makes too long.

Why not keep each checker's theorems in its own file, with `meta import` of the model? A
`meta import` keeps Mathlib out of the program's start-up, and the program stays small, but
Lake (Lean 4.37) still compiles and links the object files of every import: one model brings
hundreds of Mathlib object files into the build of `englib-check`. Run-time definitions
cannot use Mathlib's notation through `meta import` either (`x ^ 2` is Mathlib's power). So
the split stays until Lake links only what the program runs.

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
| [README](../README.md) | everybody: what Englib is, one example, where to start |
| [daily usage](daily-usage.md), [MATLAB and Octave](matlab.md), [other languages](other-languages.md) | people who calculate, in Python, MATLAB, C++, … |
| [mechanics](mechanics.md), [civil engineering](civil-engineering.md), [machine learning](machine-learning.md) | the guides of three fields, for engineers and researchers |
| [examples by problem](examples-by-problem.md) | finding a program for a question (generated) |
| [advanced checks](advanced-checks.md) | which general check fits a problem, and its limits |
| [verification and validation](research-vv.md), [VNN-LIB](vnnlib.md), [state of the art](state-of-the-art.md) | researchers |
| [certificate format](certificate-format.md), [`docs/kinds/`](kinds/), [stored proofs](stored-proofs.md) | writers of certificates and of readers, in any language |
| [custom checker](custom-checker.md) | small devices and services |
| [beginner's guide](beginners-guide.md), [tutorial](tutorial.md) | first contribution, first steps in Lean |
| this page, [methods](methods.md), [architecture](architecture.md), [CONTRIBUTING](../CONTRIBUTING.md) | contributors |
| [`docs/fields/`](fields/core.md), [classification](classification.md) | the modules of each field (generated) |
| [roadmap](roadmap.md) | where the project is going |
| [references.bib](references.bib) | bibliography of the library and of the paper |
| module docstrings | the authoritative description of each module, in the [API reference](https://englib-community.github.io/Englib/docs/) |

**Figures** are drawn by a `figures.py` in a folder of their own: `docs/figures/` for the general documents, `docs/ml-guide/`,
`docs/civil-guide/` and `docs/mechanics-guide/` for the guides. Change the script, run it, and commit the SVG files. `scripts/check_docs.py` and
`scripts/check_ml_guide.py` check them, the links, and (with `--run`) the output of the Python examples.

The website (<https://englib-community.github.io/Englib/>) is built from these
files by `scripts/build_site.py` and the `Docs` workflow, which also runs
doc-gen4 on every push to `main`.
