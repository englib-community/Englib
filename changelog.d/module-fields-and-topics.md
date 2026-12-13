- Shared lists removed, so that separate teams adding modules or examples never edit the same
  file: each model states its ANZSRC field in its own docstring (`## Field`; the module list left
  `docs/classification.json`), each Python example names its topic in its own docstring
  (`Topic: ...`, and `Question: ...` when it does not open with one), and each change adds a
  fragment in `changelog.d/` instead of editing `CHANGELOG.md` (`scripts/changelog.py --release`
  assembles them).
