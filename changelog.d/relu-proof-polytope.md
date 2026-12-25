- **`relu-proof` on polytopes, with several claims**: the input set may be the box cut by linear
  constraints `a · x ≤ b` (new optional field `inputConstraints`), and a certificate may prove
  several linear claims on the output at once (new optional field `claims`, a conjunction, such
  as "output 0 is the largest"). Leaves and lemmas may use the input constraints as facts
  (`[4, 0, i]`, multiplier at least 0); with several claims a leaf gives the multipliers of each
  (`leaves`). Old certificates keep their meaning.
- `Farkas.sound_all`: if the check passes, every input of the box that meets the constraints
  meets every claim. `Cert.VerifiedReluProof.holds` now takes the input constraints and gives
  every claim.
- Python: `relu_proof_certificate` takes `claims` and `input_constraints`; with constraints it
  first proves, as lemmas, the bounds they give to the inputs and to the first layer.
