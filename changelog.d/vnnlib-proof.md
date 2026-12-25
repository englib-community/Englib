- **`vnnlib-proof`**: a VNN-LIB query is `unsat` for a dense ReLU network. The certificate holds the
  text of the file, the network and a proof for each disjunct; the checker reads the text itself, and
  the step from the assertions as written to the proof trees of `relu-proof` is proved
  (`Core.NeuralNet.Vnnlib`: `Formula.Holds`, `dnf_sound`, `unsat_sound`; theorem
  `Cert.VerifiedVnnlib.unsat`). Python: `vnnlib_proof_certificate`.
