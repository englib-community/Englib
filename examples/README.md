# Englib examples

| You look for | Go to |
|---|---|
| an example close to your problem | [examples by problem](../docs/examples-by-problem.md): every Python example, as the question it answers |
| a check of your own calculation in a few lines | [daily usage](../docs/daily-usage.md) |
| a function that runs only where a claim is proved, in your language | `guarded_pump` in each folder, and [other languages](../docs/other-languages.md) |
| how to write a certificate in your language | [below](#certificates-from-any-language) |

## Certificates from any language

A certificate is a file with a claim, and the numbers that show why it is true. To write one from your program, copy the
helper of your language. It is one file, without dependencies:

| Language | Helper | First program to read |
|---|---|---|
| C++ | `cpp/englib.hpp` | `cpp/noise_dose.cpp` |
| Fortran | `fortran/englib.f90` | `fortran/noise_dose.f90` |
| Java | `java/englib/Englib.java` | `java/NoiseDose.java` |
| Rust | `rust/src/englib.rs` | `rust/src/bin/noise_dose.rs` |
| TypeScript | `typescript/englib.ts` | `typescript/noise_dose.ts` |
| Python | the package [`englib-cert`](../python/README.md) | `python/warren_truss.py` |

Each helper builds the certificate as nested JSON, and reads every number exactly: integers, floats as the decimal that is
written, and `q(n, d)` for a fraction such as 1/3. `check` runs the checker and gives the answer. There are also
[packages](../packages/README.md) for npm, crates.io, Maven, CMake and fpm.

## Run them

| Directory | Language | Arithmetic | Run |
|---|---|---|---|
| `python/` | Python ≥ 3.10, stdlib only | `fractions.Fraction` | `python3 warren_truss.py 4` |
| `python/Englib_truss_certificates.ipynb` | Jupyter | numpy floats → rationals | open in Jupyter |
| `cpp/` | C++17 (GCC/Clang) | `int64` rationals, `__int128` overflow detection | `make run` |
| `fortran/` | Fortran 2018 (tested with gfortran) | `int64` rationals, 128-bit overflow detection | `make run` |
| `java/` | Java ≥ 17 | `BigInteger` rationals | `java WarrenTruss.java 4` |
| `rust/` | Rust 2021, no crates | checked `i128` rationals | `cargo run --release -- 4` |
| `typescript/` | TypeScript on Node ≥ 22.18 (runs `.ts` directly), no packages | `BigInt` rationals | `node warren_truss.ts 4` |
| `certificates/` | JSON | — | `../scripts/englib-check certificates/*.json` |

Run everything and check the expected outcomes:

```bash
examples/run_all.sh                 # SKIP="java rust typescript" to skip languages
```

The examples locate the repository via `ENGLIB_HOME` (default: `../..`
relative to the example directory).

## The trusses and controllers, in detail

The first programs show the same truss and controller certificates written from Python, C++,
Fortran, Java, Rust and TypeScript. Every one follows the same pattern:

1. an **untrusted** solver computes a result (here: exact rational
   Gauss–Jordan elimination for a statically determinate Warren truss, the
   exact inverse of its statics matrix, and an exact Lyapunov certificate
   for a closed-loop double integrator);
2. it writes a JSON **certificate** ([format](../docs/certificate-format.md),
   [schema](../schemas/truss-certificate.schema.json));
3. it calls `scripts/englib-check`, which verifies the certificate in Lean
   (exit status `0` verified, `1` rejected, `2` usage error; `--json` for
   machine-readable output);
4. it tampers with one force density and confirms the checker rejects it.

The Fortran program writes the same kinds, except the assembly sequence.
The C++, Java, Rust and TypeScript programs each write seven certificates
(`truss-equilibrium`; `truss-stability` twice, with a right inverse and with
an assembly sequence; `dlti-lyapunov`; `ctlti-lyapunov`; `dlti-bounded-real`
and `ctlti-bounded-real` for a damped oscillator), check them in one call, and
check two tampered copies (a force density, and a 10 % smaller `γ²`). The
`H∞` producer is the same in every language: a floating-point Riccati solve
(doubling algorithm, `γ` by bisection, `γ²` rounded up on a `1/10⁴` grid with a
1 % margin), the storage matrix rounded to a `1/10⁴` grid, then exact `LDLᵀ`
factorisations; with fused multiply-add turned off, all five languages write
byte-identical certificates (`γ ≈ 0.281` sampled, `0.290` continuous, exact
peak `1/√12 ≈ 0.2887`). The coarse grids keep the numbers within 64-bit
rationals, which C++ and Fortran use. Python, C++, Java, Rust and TypeScript emit byte-identical equilibrium
certificates, and stability / Lyapunov certificates with the same content as
`certificates/valid_stability_warren4.json`,
`certificates/valid_stability_assembly_warren4.json` and
`certificates/valid_lyapunov_double_integrator_feedback.json`. The compiled
right-inverse producers handle statically determinate trusses (square
`[A | E]`); their assembly search is the same greedy search as in Python and
works for any truss that has an assembly sequence. The Python producer also
covers indeterminate trusses and mechanisms.

## The certificate corpus

Every `certificates/valid_*.json` must verify, and every `certificates/invalid_*.json` must be
refused, each for one reason that its name says (`invalid_h2_wrong_system.json`). CI checks both.
They double as regression tests and as test vectors for anyone writing a certificate producer.

Each example says in its docstring what it checks, what must be refused and which
certificates it writes (`--write` refreshes them). They are listed by problem in
[examples by problem](../docs/examples-by-problem.md), and each kind has its page in
[`docs/kinds/`](../docs/kinds/). A new example adds nothing to this page.

## Writing your own producer

You need only:

* exact rationals (or integers) for every number (convert floats explicitly
  and let the checker arbitrate, as in the notebook);
* the JSON layout of your kind ([`docs/kinds/`](../docs/kinds/), and its schema in
  [`schemas/`](../schemas/));
* a subprocess call to `scripts/englib-check --json`.

Remember: verification means the **stated model** is consistent. It does not
mean the structure is safe. See [DISCLAIMER.md](../DISCLAIMER.md).

## Notebook

The notebook needs `numpy`, `matplotlib` and Jupyter. With conda:

```bash
conda create -n englib -c conda-forge python=3.12 numpy matplotlib nbconvert ipykernel
conda activate englib
jupyter lab examples/python/Englib_truss_certificates.ipynb
```

`make_notebook.py` regenerates the notebook from source.
