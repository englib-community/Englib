# Englib

[![CI](https://github.com/englib-community/Englib/actions/workflows/ci.yml/badge.svg)](https://github.com/englib-community/Englib/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.1-blue)](https://lean-lang.org)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.1-blue)](https://github.com/leanprover-community/mathlib4)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![Docs](https://img.shields.io/badge/docs-website-informational)](https://englib-community.github.io/Englib/)
[![Reservoir](https://img.shields.io/badge/Reservoir-englib-blueviolet)](https://reservoir.lean-lang.org/@englib-community/englib)

**Englib proves engineering calculations.** You calculate as usual, in Python, MATLAB, C++, Fortran or with a finite
element program. You say what must be true, for example "the stress stays below 235 MPa for every load and every span
that can occur". Englib checks this again with exact fractions, by rules that are proved in
[Lean](https://lean-lang.org), a program that verifies mathematical proofs.

You need no Lean to use it. It is free, and it runs on your machine.

## Which of these results is right?

Eight programs solve the same problem: how warm does a plate get under a heater? Each runs without a warning and
draws a smooth temperature field. One is right; each of the others has a single mistake that people do make.

| Program | Reported | Usual mesh refinement study | Englib |
|---|---|---|---|
| right | 58.80 K | accepted | **proved within 1 %** |
| the support is soft, meant to be stiff | 60.46 K | accepted | **proved at least 2.0 % off** |
| wrong alloy in one strip | 60.88 K | accepted | **proved at least 3.0 % off** |
| heater area converted from rounded square inches | 57.86 K | accepted | **proved at least 1.4 % off** |
| the value at the centre reported as the average | 60.89 K | accepted | **proved at least 3.3 % off** |

A refinement study asks whether the mesh is fine enough for the equations that the program solves. Englib compares
the result with the problem **as you specified it**, and proves a range that holds the exact answer, whatever the
program did. We wrote these programs and chose their mistakes: it shows how the method works, not how often it finds
one. [All eight programs, and how to add your own](benchmarks/solver-results/README.md).

## A first check in Python

A fan turns at 600 to 1800 rpm. Does it shake by more than 0.25 mm? Here is the usual formula for a small unbalance,
with the two ends of the range:

```python
import englib

def vibration(rpm):
    """Movement in mm: natural frequency 1200 rpm, damping ratio 5 %."""
    r = rpm / 1200
    return 0.1 * r**2 / ((1 - r**2)**2 + (0.1 * r)**2)**0.5

print(round(vibration(600), 2), "and", round(vibration(1800), 2), "mm")
```

```text
0.03 and 0.18 mm
```

Both ends are fine. But a speed in between is not. Englib looks at **every** speed:

```python
try:
    englib.prove(vibration, lambda mm: mm <= 0.25, rpm=(600, 1800))
except englib.Disproved as e:
    print("at", round(e.counterexample["rpm"]), "rpm:",
          round(vibration(e.counterexample["rpm"]), 2), "mm")
    print(str(e).split(". ")[1])
```

```text
at 1201 rpm: 1.0 mm
A fix that passes the check: keep rpm at 1017 or less (now up to 1800).
```

![Both ends of the speed range pass, and the fan shakes too much in between](docs/figures/fan-speed.svg)

You get a speed that fails, and a limit that works. So the fan runs at 600 to 1000 rpm. Write this claim above your
function, and it stays there:

```python
@englib.proved(rpm=(600, 1000), ensures=lambda mm: mm <= 0.25)
def fan(rpm):
    return vibration(rpm)

print(round(fan(900), 2), "mm")
```

```text
0.13 mm
```

This claim is true, so nothing else happens: the function gives its result, as always. A call with 1300 rpm stops with an
error, because nothing was proved there.

**Install**: `pip install "englib-cert[numpy,check]"`, with Python 3.10 or later.

> ⚠️ **Engineering can bite.** A proof means the *stated model and numbers* hold. It does **not** mean a real structure
> or controller is safe. Englib is not a substitute for a qualified engineer, design codes or independent checks. Read
> [DISCLAIMER.md](DISCLAIMER.md).

## Where to start

| You | Start here |
|---|---|
| calculate with **Python** or Mathematica | [Daily usage](docs/daily-usage.md) |
| calculate with **MATLAB** (also MATLAB Online) or **Octave** | [Englib in MATLAB and Octave](docs/matlab.md): no Python needed |
| write programs in **C++, Rust, Java, TypeScript or Fortran** | [Other languages](docs/other-languages.md) |
| design **structures**, or use a **finite element** program | [Englib for civil engineers and researchers](docs/civil-engineering.md) ([PDF](https://englib-community.github.io/Englib/civil-engineering.pdf)) |
| design **machines**, or work in solid mechanics, vibration or motion | [Englib for mechanics](docs/mechanics.md) ([PDF](https://englib-community.github.io/Englib/mechanics.pdf)) |
| train or use **neural networks** and other learned models | [Machine learning: the complete guide](docs/machine-learning.md) ([PDF](https://englib-community.github.io/Englib/machine-learning.pdf)) |
| do **research** with simulations and experiments | [Verification and validation](docs/research-vv.md) |
| look for a problem **like yours** | [Examples by problem](docs/examples-by-problem.md): about 400 questions, each with a program |
| use **Lean** | [Tutorial](docs/tutorial.md), and [Englib in your Lean project](#using-englib-in-your-lean-project) |
| want to **help**, with or without Lean | [Beginner's guide](docs/beginners-guide.md) |

New to all this? The [slides](https://englib-community.github.io/Englib/slides/) explain the idea in a few minutes
([PDF](https://englib-community.github.io/Englib/slides/englib-slides.pdf)). All guides are also on the
[website](https://englib-community.github.io/Englib/).

## How it works

![Your program calculates, Englib checks, and the model stays your task](docs/figures/how-it-works.svg)

Your program, or the Python package, writes a **certificate**: a small file with the claim, and the numbers that show
why it is true. The program `englib-check` reads it and answers. So any language and any method can be used, also one
that rounds, and a mistake there can only cause a refusal.

**Why trust the answer?**

* Englib never trusts your program. It calculates again, exactly.
* The rules of the checker are theorems, verified by Lean. They have no gap: no `sorry` (an unfinished proof) and no
  `native_decide`, and only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`). This is checked
  at every change, and other proof checkers check it again every week.
* Each answer says what it does not cover: for example, that your model fits the real structure.

What is trusted, in detail: [architecture](docs/architecture.md#what-is-trusted).

## What is in Englib

The formula of the example is the simplest case. For larger problems there are ready checks: whole trusses, frames,
water networks, power grids, controllers, reactors. The [list of certificate kinds](docs/certificate-kinds.md) says what each
one proves.

The library has one folder for each engineering field, by the research classification ANZSRC 2020
([full list](docs/classification.md)). Each page below lists the models of a field and what is proved about them.

| Field | What it covers |
|---|---|
| [Core](docs/fields/core.md) | what the fields share: units, the format of catalogs of standard parts, graphs and flows, water and steam, reliability |
| [Aerospace engineering (4001)](docs/fields/aerospace.md) | flight range, lift and stall, orbits, aircraft weight and balance |
| [Automotive engineering (4002)](docs/fields/automotive.md) | stopping distance, electric range, cornering, gears and road load |
| [Biomedical engineering (4003)](docs/fields/biomedical.md) | drug dosing, blood flow, implants, infusion pumps |
| [Chemical engineering (4004)](docs/fields/chemical.md) | reactors, distillation, mixing, combustion, treatment stages |
| [Civil engineering (4005)](docs/fields/civil.md) | trusses, beams, frames, columns, foundations, soil, concrete, water networks, floods, traffic |
| [Communications engineering (4006)](docs/fields/communications.md) | radio and fibre links, error correction, routing |
| [Control engineering, mechatronics and robotics (4007)](docs/fields/control.md) | feedback loops, stability, controllability, robot arms, motion profiles |
| [Electrical engineering (4008)](docs/fields/electrical.md) | circuits, grids, power flow, motors, transformers, cables, solar |
| [Electronics, sensors and digital hardware (4009)](docs/fields/electronics.md) | logic circuits, amplifiers, filters, converters, sensors, standard parts |
| [Engineering practice and education (4010)](docs/fields/practice.md) | requirements, failure modes, tolerances, room for tools around bolts, assembly order, reliability |
| [Environmental engineering (4011)](docs/fields/environmental.md) | rivers, chimney smoke, landfills, life cycle, CO₂ |
| [Fluid mechanics and thermal engineering (4012)](docs/fields/fluid-thermal.md) | pipe flow and friction, pumps, heat exchangers, insulation, flow meters |
| [Geomatic engineering (4013)](docs/fields/geomatic.md) | surveying, levelling, satellite positioning, maps, parcel areas |
| [Manufacturing engineering (4014)](docs/fields/manufacturing.md) | drawings and tolerances, scheduling, quality control, machining, 3D printing |
| [Maritime engineering (4015)](docs/fields/maritime.md) | floating and stability, waves, ship power, draught and trim |
| [Materials engineering (4016)](docs/fields/materials.md) | fatigue, cracks, composites, creep, semiconductors |
| [Mechanical engineering (4017)](docs/fields/mechanical.md) | stresses, shafts, gears, bolts and welds, bearings, springs, vibration, engines |
| [Nanotechnology (4018)](docs/fields/nanotechnology.md) | tiny beams and sensors, tunnelling, thin layers, chip yield |
| [Resources engineering and extractive metallurgy (4019)](docs/fields/resources.md) | nuclear reactors (criticality, cooling, validation against experiments), radiation doses |
| [Other engineering (4099)](docs/fields/other.md) | silos, conveyors, crop water, calibration of sensors |
| [Industrial biotechnology (3106)](docs/fields/industrial-biotech.md) | cell growth, fermenters, sterilization, PCR |
| [Building (3302)](docs/fields/building.md) | insulation and heating, costs and quantities, lighting, ventilation, exits, BIM |
| [Banking, finance and investment (3502)](docs/fields/finance.md) | loans, NPV and IRR, bonds, break-even |
| [Environmental biotechnology (4103)](docs/fields/environmental-biotech.md) | soil cleaning by microbes, digesters, compost, lagoons |
| [Certificate checkers (mirroring the modules above)](docs/fields/checkers.md) | the JSON readers that check results from other programs, one per model |

## Using Englib from other software

**Packages.** For Python, `pip install "englib-cert[numpy,check]"` ([more](python/README.md)). For npm, crates.io, Maven
Central, CMake and fpm there are packages with the checker, or with the helpers that write certificates
([list](packages/README.md)).

**The checker alone.** `pip install englib-check`, or the archives of each
[release](https://github.com/englib-community/Englib/releases), or the container image ([`Dockerfile`](Dockerfile)):

```bash
docker run --rm -v "$PWD:/work" ghcr.io/englib-community/englib-check:<version> certificates/*.json
```

**GitHub Actions.** A step that fails when a certificate is refused, with a table of the results:

```yaml
- uses: englib-community/Englib@v0.9.9
  with:
    certificates: certificates/*.json
```

**A record of each check.** `englib-check --report FILE...` names the exact file, checker and theorem behind each answer
([the report](docs/certificate-format.md#the-report)).

## Certificates from other languages

A certificate is a JSON file, so any program can write one. The [certificate format](docs/certificate-format.md)
describes it, and the [examples](examples/README.md) show it in Python, C++, Fortran, Java, Rust and TypeScript.

## Using Englib in your Lean project

Englib is listed on [Reservoir](https://reservoir.lean-lang.org/@englib-community/englib), the
Lean package index, as `englib-community/englib`. In your `lakefile.toml`:

```toml
[[require]]
name = "englib"
scope = "englib-community"
rev = "v0.9.9"   # a release tag, or "main"
```

Then, in your project:

```bash
lake update englib     # fetch Englib, Mathlib and Physlib
lake exe cache get     # prebuilt Mathlib (never build it from source)
```

and `import Englib` (or a single module, e.g. `import Englib.Civil.Truss.Assembly`).
Your project must use the same Lean version as Englib: copy its
[`lean-toolchain`](lean-toolchain) (versions below).

For Lean users: the rules of the models live in types (`Fin n` indices, edges with `u ≠ v`, physical dimensions
`Quantity d α`), and proofs are erased when the code runs.

| Component | Version |
|---|---|
| Lean | `v4.37.1` (`lean-toolchain`) |
| Mathlib | `v4.37.1` (exact commit in `lake-manifest.json`) |
| Physlib | `v4.37.1` (units only: three small files are built) |
| SciLean | not yet (see below) |

To build Englib itself, follow the [tutorial](docs/tutorial.md#1-install).

## More documents

* [Certificate format](docs/certificate-format.md) · [Stored proofs](docs/stored-proofs.md) ·
  [Smaller checkers](docs/custom-checker.md)
* [Advanced checks](docs/advanced-checks.md) · [VNN-LIB properties](docs/vnnlib.md)
* [Architecture](docs/architecture.md) · [Organisation](docs/organization.md) · [Methods](docs/methods.md) ·
  [API reference](https://englib-community.github.io/Englib/docs/) of every module
* [Roadmap](docs/roadmap.md) · [Changelog](CHANGELOG.md) · [State of the art](docs/state-of-the-art.md)
* Paper: [`docs/paper/englib.tex`](docs/paper/englib.tex) (build: `cd docs/paper && latexmk -lualatex englib.tex`)

## Community

Englib wants engineers and experts of proofs to work together. Engineers bring models, assumptions and real work; this
needs no Lean. Experts of Lean bring proofs and tools. See [CONTRIBUTING.md](CONTRIBUTING.md) and the
[Code of Conduct](CODE_OF_CONDUCT.md).

Questions, ideas and what you would like to check: [GitHub Discussions](https://github.com/englib-community/Englib/discussions).
To measure how well a program or a model proves statements about engineering: [benchmarks](benchmarks/README.md).

Did you find a statement that could mislead somebody? Open an issue with the label **`soundness`**: it has the highest
priority.

The name follows Mathlib (mathematics) and Physlib (physics). Englib is an independent project, not affiliated with
either.

## How to cite

Englib is free software and **citeware**: if it helps your research,
teaching or engineering work, please cite it.

```bibtex
@misc{dallolio2026englib,
  author       = {Luca Dall'Olio},
  title        = {{Englib}: Machine-Checked Engineering Facts and Certificate Checking in {Lean}~4},
  year         = {2026},
  howpublished = {\url{https://github.com/englib-community/Englib}},
  note         = {Version 0.9.9}
}
```

GitHub shows a "Cite this repository" button generated from
[CITATION.cff](CITATION.cff).

## License

[Apache License 2.0](LICENSE), the same as Mathlib and SciLean. It is
permissive like MIT, and adds an explicit patent grant and explicit
disclaimers of warranty and liability (sections 7–8). See also
[NOTICE](NOTICE).

Englib was created by Luca Dall'Olio and is maintained by
**Alter Ego Engineering** together with the community. The existing code is
copyright Alter Ego Engineering; contributors keep the copyright of their
contributions, which they license under the same Apache-2.0 terms. There is
no contributor licence agreement.
