- **Proofs of other verifiers** (Python `englib_cert.aptp`): `vnnlib_proof_from_aptp` turns the case
  trees that a verifier wrote in the APTP text format into a `vnnlib-proof` certificate. The file only
  suggests the splits; nothing in it is trusted. `relu_proof_certificate` and
  `vnnlib_proof_certificate` take such suggestions as `regions`.
- **Faster search for `relu-proof` and `vnnlib-proof`**: the multipliers of an empty region come from a
  second linear program (the least total violation of its facts) instead of a simplex in pure Python. A
  property of a network with 2 hidden layers of 50 neurons took 124 s and now takes 2.6 s.
