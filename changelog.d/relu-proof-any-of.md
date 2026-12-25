- `relu-proof`: `anyOf`, a list of claims `inputs · x + objective · y ≤ bound` (`<` with `strict`) of
  which every input must meet **at least one**, in place of `objective`, `bound` and `claims`. The
  proof is by contradiction: leaves and lemmas may suppose that every claim is broken (fact
  `[5, 0, i]`). Theorems `Farkas.sound_any`, `Cert.VerifiedReluProof.holds_any` and
  `Cert.VerifiedReluProof.unsafe_empty`. Python: `relu_proof_certificate(any_of=...)`, and
  `ReluCounterexample` (a `ValueError`) with the exact input when what is asked is false.
  Certificates written before are accepted as before. For users of the Lean library:
  `Farkas.claims` is empty for a query with claims `any`, so `VerifiedReluProof.holds` says
  nothing about those; `holds_any` does.
- `relu-proof`: a refusal because the multipliers do not suffice is `"not-proved"` in
  `englib-check --json`.
