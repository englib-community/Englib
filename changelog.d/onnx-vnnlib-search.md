- **More answers on the competition's queries** (`onnx-vnnlib-proof`): @NEW@ of the 431 instances tried of the
  2026 competition get a proof or a solution in 120 s of CPU time each, in place of @OLD@. The search bounds
  weighted sums of the claims, chooses the input to halve with quick bounds and never the same one without
  end, and splits on neurons for many boxes at once. It looks for solutions with random inputs, ever nearer to the
  best ones, near the boxes that resist, and among the corners of the box. For small networks it finds the best
  slopes by linear programming (with scipy); `net_graph_proof_certificate` uses this too.
- **Proofs from another verifier**: `verifier_hints` turns the list of the cases that a verifier proved into the
  `hints` of the producers. Tried with α,β-CROWN 0.8.1: `examples/python/recorders/record_abcrown.py` records its
  cases, and `examples/python/verifier_hints.py` checks a recorded run.
- The results on the competition's instances are compared with those that its organisers publish.
