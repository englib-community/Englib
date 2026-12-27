# Tutorial: from zero to a verified truss

This tutorial shows the Lean side of Englib: how a certificate is checked, and how to state and prove a fact. It takes
about 20 minutes after the downloads, and needs no experience with Lean.

You only want to check your own calculations? Then you need step 1, part A or B, and [daily usage](daily-usage.md).
[Examples by problem](examples-by-problem.md) helps you to find a program close to your problem.

[1 Install](#1-install) · [2 Check a certificate](#2-check-a-certificate-no-lean-knowledge-needed) ·
[3 Write certificates](#3-produce-certificates-from-your-own-program) ·
[4 A fact in Lean](#4-state-and-prove-a-fact-in-lean) · [5 Control](#5-control-example) ·
[6 Where to go next](#6-where-to-go-next)

## 1. Install

There are three ways. Take the first one that has what you need.

| You want | Take | Time and space |
|---|---|---|
| to check calculations with the last release, 0.9.4 | A | a minute |
| the newest functions, such as `englib.proved` | B | a minute |
| the newest checks too, or to write Lean | C | about 5 GB of downloads |

### A. The last release

```bash
pip install "englib-cert[numpy,check]"
```

This gives the Python packages `englib` and `englib_cert`, and the checker `englib-check`. You need Python 3.10 or later.

### B. The development version of the Python package

```bash
pip install "englib-cert[numpy,check] @ git+https://github.com/englib-community/Englib@main#subdirectory=python"
```

This brings `englib.proved`, `englib.prove`, stored proofs and the command `englib`, which will be in release 0.9.5. The
checker is still that of release 0.9.4. It can check formulas, but it does not know what was added after it. Then it says
`unknown certificate kind …`, or `unknown operation min`. In that case, do part C too.

### C. Englib with Lean

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
git clone https://github.com/englib-community/Englib && cd Englib
lake exe cache get     # downloads prebuilt Mathlib (~5 GB); never skip this
lake build
```

`elan` brings the right version of Lean. `lake` is the program that builds Lean projects.

To use the newest checker from Python, compile it, and say where it is:

```bash
lake build englib-check
export ENGLIB_CHECK="$PWD/.lake/build/bin/englib-check"
pip install "./python[numpy]"
```

Editor: VS Code with the *Lean 4* extension. Open any `.lean` file: a panel shows goals and errors while you write.

## 2. Check a certificate (no Lean knowledge needed)

A certificate is a file with a claim, and the numbers that show why it is true. Check one that is right and one that is
wrong. (With part A or B, write `englib-check` in place of `scripts/englib-check`, in a copy of the repository.)

```bash
scripts/englib-check examples/certificates/valid_triangle.json
scripts/englib-check examples/certificates/invalid_equilibrium.json
```

```text
OK   examples/certificates/valid_triangle.json  (nodes = 3, dim = 2, elements = 3)
FAIL examples/certificates/invalid_equilibrium.json: node 0: the forces do not balance along x. The member forces plus the load plus the reaction add up to -0.333334, not 0
```

Open `valid_triangle.json`. It holds the positions of three nodes, three bars with their force divided by their length
(`q`, the *force density*), a load on the top node, two supports and their reactions. The checker proved that the forces
balance at each node. [Certificate format](certificate-format.md) describes such files.

## 3. Produce certificates from your own program

```bash
cd examples/python && python3 warren_truss.py 6
```

```text
VERIFIED warren_6.json
REJECTED warren_6_tampered.json  (node 0: the forces do not balance along x. The member forces plus the load plus the reaction add up to 2, not 0)
```

(These are the last two lines of the output.) The program calculated a truss, wrote its certificate and had it checked.
Then it changed one force, and the checker noticed.

Only two calls belong to Englib: `to_certificate` writes the file, and `check` runs the checker. The same program
exists in C++, Fortran, Java, Rust and TypeScript, in `examples/`. The notebook
`examples/python/Englib_truss_certificates.ipynb` does it for a solution with **rounded** numbers.

## 4. State and prove a fact in Lean

This step and the next need part C of the installation.

Create `Scratch.lean` at the repository root:

```lean
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation
open Englib

-- A two-bar truss: nodes (0,0), (2,0), (1,1); bars 0–2 and 1–2; no bottom chord.
def m : Mesh 3 2 ℤ :=
  Mesh.ofDecide ![![0, 0], ![2, 0], ![1, 1]] [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩]

def bc : Boundary m where
  supports := [Support.pinned 0 (by decide), Support.pinned 1 (by decide)]
  nonempty := by simp
  attached := by decide

-- Load (0, -2) at the apex; both bars in compression (q = -1).
def sol : TrussSolution bc where
  q := ![-1, -1]
  P := ![0, 0, ![0, -2]]
  r := ![![1, 1], ![-1, 1], 0]

theorem sol_valid : sol.Valid := by decide +kernel

-- A free consequence from the library:
example : ∑ i, (sol.P i + sol.r i) = 0 := sol_valid.1.force_balance
```

Run `lake env lean Scratch.lean`. No output means that Lean verified every statement. Change a reaction to a wrong value
and run it again: Lean points at the false claim.

Things to notice:

* `⟨0, 2, by decide⟩` is an edge **with a proof** that `0 ≠ 2`; try
  `⟨1, 1, by decide⟩`.
* `Mesh.ofDecide` refuses coincident nodes at compile time.
* `Support.pinned 0 (by decide)` needs a proof that `d > 0`.

## 5. Control example

A system with two states, one input and one output. The sizes are part of its type, so Lean refuses a connection that
does not fit.

```lean
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation
open Englib

def G : DLTI ℤ 2 1 1 where
  A := !![1, 1; 0, 1]
  B := !![0; 1]
  C := !![1, 0]
  D := 0

-- Superposition holds for every system, by a library theorem:
example (x y : Fin 2 → ℤ) (u v : ℕ → Fin 1 → ℤ) (k : ℕ) :
    G.traj (x + y) (u + v) k = G.traj x u k + G.traj y v k :=
  G.traj_add x y u v k

-- Connecting G (1 output) into a 2-input system is a type error:
-- StateSpace.series G (H : DLTI ℤ 3 2 1)   -- does not typecheck
```

## 6. Where to go next

* Read the statements in `Englib/Civil/Truss/Equilibrium.lean`: the docstrings
  explain the model and its limits.
* Want to add something? Read the [beginner's guide](beginners-guide.md).
* [architecture.md](architecture.md) for the design and
  [roadmap.md](roadmap.md) for open problems.
* Before relying on anything: [DISCLAIMER.md](../DISCLAIMER.md).
