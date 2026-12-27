- **Claims beside the code** (Python package `englib`): `@englib.proved(flow=(0, 1), ensures=lambda y: …)`
  states a claim about a function on ranges of its inputs. The first call proves it, stores the proof in a
  file, and raises `Disproved` (with a counterexample) or `NotProven`; each later call only checks that its
  inputs are in the proved ranges, and raises `OutsideProof` otherwise. For networks (`englib.network`: layers,
  operations, an ONNX file, a PyTorch `Sequential`), as they run in their number format or in integers, and for
  design formulas. The lightest check that proves the claim is chosen by itself.
- One call for a common question: `englib.same_class`, `close_to`, `trend`, `error_rate`, `few_tests` (its
  exception names the next test), `vnnlib`; `englib.require` checks any certificate and raises;
  `englib.report` lists what was proved, assumed and skipped in the process.
- **Stored proofs**: a file format for all languages (`docs/stored-proofs.md`,
  `schemas/stored-proof.schema.json`), with sample files that a reader must take or refuse
  (`examples/stored-proofs`). Modes `auto`, `stored` and `check` (`ENGLIB_MODE`).
- `englib.solve` and the other checks now raise `englib.CheckerMissing` (still a `RuntimeError`) when the
  checker gives no clear answer, and `Disproved`, `OutsideProof`, `StaleProof` are told apart.
- `englib.prove(function_or_network, claim, **ranges)` proves a claim once, without a decorator. Functions with
  `englib.proved` also take numpy arrays and pandas columns (the exception names the row), dictionaries,
  dataclasses and methods, and ranges in annotations (`englib.Range`).
- The command `englib prove | check | status` for the stored proofs of a project, with exit statuses for continuous
  integration, and a pytest plugin (`pytest --englib`): each claim is a test, with one summary of what is assumed.
- **Fixed**: `if x == 3` in a formula given to `robust`, `within` or `root` was read as false without a word, so the
  proof could be about another function. A comparison now needs one answer on the whole ranges, or raises an error
  that names the line. Constants of the type `np.float64` work again with numpy 2. `x ** 0.25` works, and
  so do `abs`, `np.minimum`, `np.maximum` and `np.hypot`.
- `englib.solve(K, f, x)` no longer accepts a wrong `x` with a large error in its summary: beyond 0.1 % it raises
  (`rel=None` gives the old behaviour). `within` and `robust` raise `Disproved`, with the inputs, for a false limit.
  Searches that find nothing raise `NotProven` (still a `ValueError` where it was one) and respect `strict=False`.
