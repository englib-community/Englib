- **Networks ten times larger, or ten to a hundred times faster** (`net-graph-proof`, `net-graph-deployed`,
  `onnx-vnnlib-proof`, `neural-loop`): the checker finds up to 256 backward bounds in one sweep, on packed integers
  (`Englib.Core.Lanes`, `Englib.Core.NeuralNet.Sweep`, `Englib.Core.NeuralNet.GraphFast`). A residual network with
  13,000 neurons and a dense one with 5 million weights take a minute or two of CPU time. Every
  certificate that was accepted still is: what the quick bounds do not prove is checked again as before
  (`GraphFast.check_of_check`, `GraphFast.jobsOk_of_check`).
- **Networks that are nearly the same** (`onnx-vnnlib-proof`, `twins`): the checker bounds the difference of each
  node from its twin in the other network, so that a query on the difference of the outputs of a network and its
  changed copy can be proved. 14 of the 50 queries of the competition on such pairs are proved in 120 s of CPU time each;
  before, none.
- **Search**: `onnx_vnnlib_proof_certificate` halves the inputs by trying each of them, and shares the work between
  disjuncts. It answers 182 of the 186 ACAS Xu queries of the 2026 competition in 120 s of CPU time each, in place
  of 132. `net_graph_proof_certificate` and `onnx_vnnlib_proof_certificate` take the splits and slopes of another
  verifier as `hints`.
