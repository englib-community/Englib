- **Network graphs run in floating point** (`net-graph-float-bounds`): the graphs of
  `net-graph-bounds` (convolutions, batch normalisations, residual sums, max pooling, leaky ReLU)
  with the precisions of `relu-float-bounds` (`format`, `products`, `output`, `subnormals`).
  Affine rows are summed in any order, sums and leaky ReLU products rounded (in `format`,
  then in `output`), ReLU and pooling exact. The sigmoid, tanh and softmax are refused: no
  proved floating-point model.
- Proved: every input in the box gives, for every rounding allowed and every order of the sums,
  outputs in the claimed box (`Englib/Core/NeuralNet/GraphFloat.lean`).
- Python: `englib_cert.neural_net_graph_float`; example `examples/python/residual_graph_float.py`
  (a residual CNN in binary16, whose exact-arithmetic bounds are refused).
