- **New kind `net-graph-proof`** (`Englib.Core.NeuralNet.GraphProof`): linear claims on the outputs of a network
  graph (convolutions, batch normalisations, residual connections, max pooling, ReLU and leaky ReLU, sigmoid,
  tanh, softmax by its range) for every real input of a box, by case splits and backward linear bounds that
  the checker computes. `GraphProof.goBack_le`, `leakyConst_le`, `maxConst_le`, `sound_all`, `sound_any`;
  `Cert.VerifiedGraphProof.holds`, `holds_any`. Python: `net_graph_proof_certificate`; example
  `examples/python/cnn_proof.py` (a network read from ONNX).
