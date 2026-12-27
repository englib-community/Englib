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
