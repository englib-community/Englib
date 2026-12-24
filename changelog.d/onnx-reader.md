- **ONNX reader** (`englib_cert.onnx_nodes`): reads an ONNX file into the nodes of
  `net-graph-bounds` and `net-graph-slopes`. It decodes the protobuf itself, so it needs no
  `onnx` package.
- It takes `Gemm`, `MatMul`, `Conv`, `BatchNormalization` (folded in binary64), ReLU, leaky
  ReLU, sigmoid, tanh, softmax, `Add`, `Sub` and `Mul` by constants, `MaxPool`, `Flatten`,
  `Reshape`, `Identity` and `Dropout`.
- Weights in float32, float64, float16 or bfloat16 become exact fractions. Tested against the
  ONNX reference evaluator.
- New example `examples/python/onnx_import.py` with a small residual CNN
  (`examples/models/small_cnn.onnx`).
