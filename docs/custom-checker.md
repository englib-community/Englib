# A checker with only the kinds you need

The published `englib-check` checks every certificate kind. For an embedded device, a small
container or a web service that needs a few kinds, build a smaller one from the same code. The full
one is a download of less than 6 MB (23 MB installed), and most users need nothing smaller. The script comes with release 0.9.5.

```bash
python3 scripts/build_checker.py --list                       # the kinds of each field
python3 scripts/build_checker.py --kinds few-tests-validation,onnx-vnnlib-proof -o my-check
python3 scripts/build_checker.py --field Civil --kinds pump -o my-check
```

`--kinds` takes certificate kinds, `--field` a folder of `Englib/Cert/` (every kind in it); both may
be repeated. You need a checkout of Englib and Lean, as for `lake build englib-check`; no tracked
file changes. The program is for the system it is built on.

Measured on Linux x86_64:

| Kinds | Installed | Download (xz) |
|---|---|---|
| all 484 | 23.2 MB | 5.7 MB |
| 26 of machine learning and statistics | 6.3 MB | 1.7 MB |
| `few-tests-validation`, `onnx-vnnlib-proof` | 4.6 MB | 1.3 MB |
| `few-tests-validation` | 3.4 MB | 0.9 MB |

A start is fast with every build: about 3.3 ms of CPU time and 14 MB of memory for all kinds, 2.5 ms
and 12 MB for one (300 starts on the same small certificate, measured when there were 474 kinds).

**Why some megabytes?** The program needs nothing else: no Lean, no Mathlib, and only the standard
libraries of the system. Lean's own runtime is less than 3 MB of it. The rest is the code of the
checks, about 40 kB for each kind. Lean writes a separate copy of a loop for each use, which costs size and gives
speed.

## What stays the same, and what does not

The checks are the same proved functions as in the full checker, so a certificate of a kind that the
build has gets the same answer, character for character. CI checks this on every example of two
builds (`scripts/check_custom.py`).

A certificate of a kind that the build leaves out is never accepted. The answer says that nothing
was checked, and which checker has the kind (exit status 1):

```
FAIL beam.json: not checked: this custom build of englib-check does not have the kind beam; the
full englib-check 0.9.4 has it (--version lists the kinds of this build)
```

With `--json` its `outcome` is `"kind-not-in-build"`, where a false or malformed certificate has
`"refused"`. A misspelt kind is `unknown certificate kind`, as in the full checker.

* `--version` says that the program is a custom build and lists its kinds.
* `--report` adds the field `customBuild` with the same list
  ([the report](certificate-format.md#the-report)).
* `requirements` and `assurance-case` certificates point to other certificates: include the kinds of
  those too. Evidence of a kind that is left out counts as failed, with the message above.
* A certificate without `kind` is a `truss-equilibrium` one; include that kind if you use such files.

## Where to use it

From Python, give the program to `check`: `check(certs, checker="path/to/my-check")`. In a container,
copy it in place of the full one: it needs only a C library, as in the [`Dockerfile`](../Dockerfile).
The published container image and the GitHub Action hold the full checker.

On Linux the script also places the code that runs at start side by side (`scripts/startup.ld`), so
that a start reads less of the program. With no `--kinds` and no `--field` it builds the full checker
that way. Custom builds are tested on
Linux only; on Windows expect a larger program, as the linker keeps more of Lean's own code there.
