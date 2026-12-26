- **New kind `quantized-graph-proof`** (`Englib.Core.NeuralNet.IntGraph`): linear claims on the integer outputs of an
  8-bit network with convolutions, depthwise convolutions, dense layers, residual additions, max and average pooling,
  and fused ReLU or ReLU6, for every integer input of a box. The proof goes back through lines with case splits, in
  integers only; no 32-bit accumulator can overflow. `IntGraph.sound`, `check_fits`, `goBack_le`, `convRow_sum`;
  `Cert.VerifiedIntGraph.holds`, `fits`, `samples_eq`. A certificate may hold outputs recorded on the device, which the
  checker reproduces.
- **Requantisation rules as named, versioned laws** (`Englib.Core.NeuralNet.Requant`): ONNX `QLinearConv` and
  `QLinearMatMul`, the portable kernel of ONNX Runtime, LiteRT (TensorFlow Lite) and CMSIS-NN with one or two roundings,
  and the average pooling of LiteRT. Every law is monotone (`Law.run_mono`) and within a bound of its real factor
  (`Law.near`); CMSIS-NN and LiteRT give the same integers (`cmsisDouble_eq`, `cmsisSingle_eq`).
- Python: `quantized_graph_proof_certificate`, `quantize_graph`, `int_graph_eval`, `requantize`,
  `fixed_point_multiplier`; example `examples/python/integer_cnn.py`.
