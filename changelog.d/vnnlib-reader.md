- **VNN-LIB properties**: a reader of the property format of the neural-network verification
  competition (`englib_cert.vnnlib`; the version 1 form: `declare-const X_i`/`Y_j Real`,
  `assert` with `and`, `or` and comparisons of linear terms; exact decimals; errors with the
  line for what is not taken). `vnnlib_proof_certificate` turns a property and a dense ReLU
  network into a `vnnlib-proof` certificate, or raises a counterexample checked in exact arithmetic.
  Page `docs/vnnlib.md`, example `examples/python/vnnlib_property.py`, tests
  `python/tests/test_vnnlib.py`.
