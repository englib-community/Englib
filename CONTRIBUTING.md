# Contributing to Englib

Thank you for helping! Englib aims to be a community library where
engineers and formalizers meet: engineers bring models, invariants and real
workflows; formalizers bring proofs and infrastructure. Both are equally
welcome, and so are documentation, examples, and bug reports.

**New here?** Start with the [beginner's guide](docs/beginners-guide.md): it goes step by step, from the installation to
the pull request.

**No Lean?** These help as much as code, and an [issue](https://github.com/englib-community/Englib/issues) in plain words
is enough:

- say that a model, a limit or a rule is wrong or misleading (label `soundness`);
- review a rule that was copied from a law or a standard, if you know it well;
- propose a model from your field, with its assumptions and a source;
- say which page or message you did not understand.

[Ground rules](#ground-rules) · [Development setup](#development-setup) ·
[Pull request checklist](#pull-request-checklist) · [Labels](#labels) · [Naming](#naming-and-style)

## Ground rules

1. **No `sorry`, `admit` or `native_decide`** in `Englib/` or `Tests/`.
   If a theorem is not proved yet, do not state it as a theorem: state the
   specification as a `def ... : Prop`, prove what you can, and open an
   issue for the rest. Work-in-progress belongs on a branch or in a draft PR.
2. **Statements matter more than proofs.** Every public definition and
   theorem needs a docstring saying, in engineering language, what it means
   and what it does *not* mean (units, sign conventions, idealisations).
   Reviewers will spend most of their time on statements.
3. **Exact first.** Prefer formulations over `ℤ`/`ℚ`/arbitrary rings or
   fields that are exactly checkable; floating point belongs in certificates
   with explicit error handling.
4. **Small imports.** Import the specific Mathlib files you need, never
   `import Mathlib`. Modules that need only Lean core stay Mathlib-free.
5. **Every Bool checker has a soundness theorem** linking it to the `Prop`. A theorem can be true and
   say nothing: `1 / 0 = 0` and `√(−1) = 0` in Lean, a negative mass passes a limit, and "for all"
   holds for an empty list. A checker refuses such inputs (`Cert.possible?`, `Cert.needSome`,
   `Formula.Defined`).
6. **Mathlib conventions**: naming (`snake_case` theorems, `UpperCamelCase`
   types and `Prop`s), a docstring on every definition, lines of at most 100
   characters, and the standard file header. Every file under `Englib/` is a module, as in
   Mathlib: `module`, then `public import` lines, then the module docstring, then
   `@[expose] public section`:
   ```lean
   /-
   Copyright (c) 2026 Your Name (or your employer). All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Your Name
   -/
   module

   public import Mathlib.Data.Rat.Defs

   /-!
   # Title
   -/

   @[expose] public section
   ```
   `@[expose]` lets other files see the bodies of your definitions, so `decide` and the
   checkers can compute with them. `python3 scripts/to_modules.py FILE.lean` turns an ordinary
   file into this form.
   Mathlib's style linters run on every build of the library
   (`lakefile.toml`); `lake env lean scripts/Lint.lean` runs the Batteries
   environment linters. CI fails on any warning.
7. Code is contributed under the Apache License 2.0 (inbound = outbound).
   You keep the copyright of your contributions: put your name (or your
   employer's) in the header of files you create, and add yourself to the
   `Authors:` line of files you change substantially. There is no
   contributor licence agreement. Sign off every commit
   (`git commit -s`), which certifies the
   [Developer Certificate of Origin](https://developercertificate.org/):
   you have the right to submit the work under the project's license.

## Development setup

```bash
lake exe cache get          # prebuilt Mathlib (never build Mathlib from source)
lake build                  # library
lake test                   # Tests/ (all checks run at build time)
scripts/englib-check examples/certificates/*.json
```

The quick checks of CI, in one command (`--lean` adds the ones that need a build):

```bash
python3 scripts/regen.py    # after any change: writes the generated files again
scripts/check_fast.sh       # generated files, folder rules, documents, Python tests, slides
```

On shared machines, `nice -n 19 lake build` leaves time for others.

To audit axioms of a theorem: `#print axioms Englib.Mesh.Equilibrium.force_balance`
should list only `propext`, `Quot.sound`, `Classical.choice`. To audit the
whole library (as CI does): `lake env lean --run scripts/CheckAxioms.lean`.

## Pull request checklist

- [ ] `lake build --wfail` and `lake test` pass, `lake env lean scripts/Lint.lean` is clean
- [ ] no `sorry` / `admit` / `native_decide`
- [ ] commits signed off (`git commit -s`, Developer Certificate of Origin)
- [ ] docstrings for all new public declarations, including scope/limitations
- [ ] a test in `Tests/` (a `decide +kernel` example or a `#guard`)
- [ ] the module's docstring has `## Summary` and `## Field` (its row in `docs/fields/` is
      generated), a fragment in `changelog.d/`, and `python3 scripts/regen.py` was run
- [ ] a new kind: started with `scripts/new_kind.py`, and every copied docstring rewritten
- [ ] if you changed an example in a document: `python3 scripts/check_docs.py --run` agrees with its output
- [ ] if the certificate format changed: its page `docs/kinds/<kind>.md`, the JSON
      schema, and all language examples updated

## Labels

* **`soundness`**: a statement is wrong, misleading, or easy to misuse. Highest
  priority; see `DISCLAIMER.md`.
* `new-domain`: proposals for new engineering areas (please start with an issue
  describing the model, its assumptions and a reference textbook).
* `good first issue`, `docs`, `examples`, `cert-format`.

## Naming and style

Follow the Mathlib naming conventions (`lowerCamelCase` defs, `snake_case`
theorems, `UpperCamelCase` types and `Prop`-valued structures). Keep
lines ≤ 100 characters. Namespaces: `Englib.<Domain>`.

## Code of conduct

Participation is governed by `CODE_OF_CONDUCT.md`.
