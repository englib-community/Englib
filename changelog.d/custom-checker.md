- **A checker with only the kinds you need**: `python3 scripts/build_checker.py --kinds ... --field ...`
  builds `englib-check` from the same proved code with a part of the certificate kinds, for devices,
  small containers and web services ([page](docs/custom-checker.md)). A kind it leaves out is
  answered "not checked" (`"outcome": "kind-not-in-build"`), never accepted; `--version` and
  `--report` list its kinds.
- `englib-check --version` prints the version. `--report` now names the function and type behind the
  verdict for `requirements` and `assurance-case` too (they were `null`). `requirements`,
  `assurance-case` and `truss-equilibrium` are listed by their own checker modules, like every other
  kind.
