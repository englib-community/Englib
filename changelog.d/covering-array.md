- **New kind `covering-array`** (`Englib.Core.Experiment.Covering`): a list of tests has every combination of the
  levels of any two (or three, …) factors, with any numbers of levels. Combinations may be forbidden; one that no
  test has must hold a forbidden one, or be proved impossible from them, or be listed as not covered; the missing ones
  are named. Proved: `Cert.VerifiedCovering.covered`, `isComplete`, and a lower bound on the number of tests of any
  such plan (`le_length`).
- Python: `covering_plan`, `covering_certificate`. Example: `examples/python/covering_configurations.py`.
