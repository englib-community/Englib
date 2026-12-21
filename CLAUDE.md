# Englib

Lean 4 library of engineering models with proved theorems, plus checkers for results computed by
other programs. A solver in any language writes a JSON certificate with exact fractions; a Lean
checker accepts it (with a proof) or says what is wrong. The solver is never trusted.

Goal: a complete, general and useful community library. Public repository:
`englib-community/Englib` (Apache-2.0). Website: https://englib-community.github.io/Englib/

## Where things are

- `Englib/Core/`: shared foundations. `Englib/<Field>/`: one folder per group of ANZSRC 2020
  (each model states its 6-digit field in the last section of its docstring, `## Field`;
  `docs/classification.json` holds the classification, `docs/classification.md` is generated).
  `Englib/Cert/`: JSON checkers, same tree as the models they check. `Englib/Run/`: JSON without
  `Lean`, for the checker. Light checkers (no Mathlib at run time) split a model into
  `Model/Defs.lean` (what the checker runs) and `Model.lean` (theorems), and a checker into
  `Checker.lean` and `Checker/Meaning.lean` (theorems needing Mathlib); `docs/organization.md`.
- `CheckCert.lean`: the command-line checker, run through `scripts/englib-check`. Its code is in
  `Englib/Cert/Check.lean`, compiled by `lake build`. Each checker module ends with its kinds and
  their handlers (`namespace Englib.Cert.Kinds.<Module>`); `Englib/Cert/Registry.lean` joins them
  and is generated. `lake build englib-check` compiles `CheckCert.lean` to one native program of a
  few MB (no Mathlib; `scripts/check_light.py`), the one in the release archives, wheels and image.
- `Tests/`: checked when built, one file per topic (`Tests/LQR.lean`, …); a new module's tests go
  in the file of its topic or a new one. `examples/certificates/`: `valid_*` must pass, `invalid_*` must fail.
- `python/englib_cert/`: Python producers, one module per field or topic (`_common.py`: shared
  helpers); each module lists its exports in `__all__`, and `__init__.py` is generated from them. `examples/{python,cpp,fortran,java,rust,typescript}`: example producers.
- `schemas/`: JSON Schemas. `action.yml`: the reusable GitHub Action.
- `docs/organization.md` (layout, module template), `docs/methods.md` (which Core method to build
  on), `docs/roadmap.md`,
  `docs/certificate-format.md` (general rules; one page per kind in `docs/kinds/`), `docs/paper/`.

## Rules (CONTRIBUTING.md has the full list)

- No `sorry`, `admit` or `native_decide`. Only the three standard axioms; CI checks every declaration.
- Every definition and public theorem has a docstring saying what it means and what it does not
  (units, signs, simplifications). Never claim that a real structure or device is safe.
- Work over exact numbers (`ℤ`, `ℚ`, any field). Every Bool checker has a soundness theorem.
- Fields never import each other: shared code moves to `Core`. Nothing outside `Cert` imports `Cert`.
- Import specific Mathlib files. `Core.Graph` and `Core.Country` import nothing;
  `Core.Compliance` imports only `Core.Country`.
- `Core.Units` uses Physlib's dimensions; import only `Physlib.Units.*`. The Physlib, Mathlib and
  Lean versions move together.
- No magic numbers. Make every constant a parameter, or name, document and cite it. A design check
  names its law and version (`BucklingLaw`); a released law never changes, it gets a new version.
- Engineering is not only applied physics: in some domains, complying with a law or standard is the
  proof. Keep mathematical, model and compliance claims apart (`docs/architecture.md`). Never
  transcribe a rule from memory: cite issuer, edition, clause and jurisdiction, and have it reviewed.
- The country is a parameter (`Core.Country`, ISO 3166): a national regulation is data, never a
  type, module or certificate kind of its own.
- A validated model must refuse use outside its range: use `Core.Validity` (the proof needs
  membership in the range), with the range computed from the tests.
- Never post issues, comments or messages in the user's name; draft the text instead.
- Light and fast: the checker must stay as fast and as small as possible (quick download, low
  memory), standalone and in every language package, and scale near-linearly on real problem
  sizes. No all-pairs loops; measure time, binary size and peak memory. Run-time code imports
  only `Init` and `Std` (no Mathlib, no `Lean`); its theorems go in separate modules.
- Lines of at most 100 characters; standard file header; any warning fails CI.

## Commands

```bash
lake exe cache get                   # first time; never build Mathlib
nice -n 19 lake build --wfail && nice -n 19 lake test
python3 scripts/regen.py             # after any change: every generated file (Englib.lean, the
                                     # registry of kinds, schemas, indexes); also after a merge
                                     # conflict in a generated file (never resolve those by hand);
                                     # a new example names its topic in its docstring ("Topic: ...")
scripts/check_fast.sh [--lean]       # the quick checks of CI in one command
lake env lean scripts/Lint.lean
lake env lean --run scripts/CheckAxioms.lean
scripts/englib-check examples/certificates/valid_*.json
```

`scripts/ci_local.sh` runs the Lean CI job, but rebuilds Englib from scratch. Prefer GitHub
Actions for full runs.

## When changing things

- New module: give it `## Summary` (its row in `docs/fields/`) and `## Field` sections, run
  `regen.py`, add a test in `Tests/` and a fragment in `changelog.d/`. No shared file is edited
  by hand.
- New certificate kind: start with `python3 scripts/new_kind.py OLD-KIND NEW-KIND Field.Module`
  (copies a similar kind into new files; `docs/methods.md` says which Core method fits). It has
  its handler and help line at the end of its own checker module (`Check.lean` is never
  touched, `regen.py` updates the registry), schema (shared pieces from
  `schemas/common.schema.json`), its page `docs/kinds/<kind>.md` (title, then the table
  `| `kind` | Claim |`; `regen.py` lists it), Python producer, valid and invalid examples.
- `README.md` and `examples/README.md` stay small: general text only, no entry per module, kind
  or example.
- Every change: a fragment in `changelog.d/` (never edit `CHANGELOG.md` by hand between releases).
- Release: the version is in `lakefile.toml`, `python/pyproject.toml` (also its `check` extra),
  `python/checker/pyproject.toml`, `fpm.toml`, `CITATION.cff`, `README.md` and `CHANGELOG.md` (`python3 scripts/changelog.py --release X.Y.Z` assembles the fragments);
  then run `python3 scripts/schemas.py` (it copies the version into
  `Englib/Cert/Fields.lean`). Tag `vX.Y.Z`; Reservoir reads these tags. The tag starts
  `image.yml` (container image on ghcr.io), `pypi.yml` (`englib-cert` on PyPI) and `checker.yml`
  (the native checker: archives on the GitHub release, wheels of `englib-check` on PyPI).
  Publishing the GitHub release (a draft until then) starts `npm.yml`, `crates.yml`,
  `maven.yml` and `cmake.yml`, which package those archives (`packages/`) for npm, crates.io,
  Maven Central (left for a person to publish in the Central Portal unless the variable
  `MAVEN_PUBLISHING` is `AUTOMATIC`) and CMake (attached to the release).
- Sign commits off (`git commit -s`).

## Reservoir

There is no upload. Reservoir scans GitHub and needs a public non-fork repository, a root
`lake-manifest.json`, a recognised open-source license and 2 stars. All are met. Its scan uses GitHub
code search, so a repository missing from that search is not found. Check the listing at
https://reservoir.lean-lang.org/@englib-community/englib. The package details it shows come from
`lakefile.toml` (preview: `lake reservoir-config`) and from the GitHub description and topics.
