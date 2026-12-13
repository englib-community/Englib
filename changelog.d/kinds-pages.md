- Documentation: `docs/certificate-format.md` (4,500 lines) is split into one page per kind,
  `docs/kinds/<kind>.md`, each starting with the kinds it documents and what they claim. The
  table of kinds is generated from those pages by `scripts/kinds_index.py` (run by
  `scripts/regen.py`), grouped by field, and now lists all 185 kinds; the hand-kept table missed
  28 and linked `truss-equilibrium` to the wrong section. The website has a page per kind.
