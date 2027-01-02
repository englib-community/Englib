# Instructions for coding agents

The instructions of this repository are in [CLAUDE.md](CLAUDE.md): layout, rules, commands and how
to add a model or a certificate kind. Read that file whatever tool you are; it is not repeated here.
People read [CONTRIBUTING.md](CONTRIBUTING.md), which has the full rules.

The shortest path:

```bash
lake exe cache get                      # first time only; never build Mathlib
lake build --wfail && lake test
scripts/englib-check examples/certificates/valid_*.json
python3 scripts/new_kind.py OLD-KIND NEW-KIND Field.Module   # a new certificate kind
python3 scripts/regen.py                # after any change
```

Three rules that a change must not break: no `sorry`, `admit` or `native_decide`; only Lean's three
standard axioms; never claim that a real structure or device is safe.
