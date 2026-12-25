- **VNN-LIB properties**: a reader of the property format of the neural-network verification
  competition (`englib_cert.vnnlib`; the version 1 form: `declare-const X_i`/`Y_j Real`,
  `assert` with `and`, `or` and comparisons of linear terms; exact decimals; errors with the
  line for what is not taken). `vnnlib_relu_proofs` turns a property and a dense ReLU network
  into `relu-proof` certificates, one per disjunct of the unsafe set (a non-negative
  combination of its atoms shown positive on the input set; the box cut in pieces when one
  combination does not serve), or raises a counterexample checked in exact arithmetic;
  `vnnlib_plan_check` compares the certificates with the property. No new kind. Page
  `docs/vnnlib.md`, example `examples/python/vnnlib_property.py`, tests
  `python/tests/test_vnnlib.py`.
