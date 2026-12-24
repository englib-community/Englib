- **New kind `net-graph-bounds`** (`Englib.Core.NeuralNet.Graph`): output bounds for networks
  given as graphs of operations. It covers dense and sparse layers, 2-D convolutions with stride
  and padding, per-channel scales (batch normalisation at inference), ReLU, leaky ReLU,
  residual sums, 2-D max pooling, sigmoid, tanh and softmax.
- The network means its value over the real numbers. `e^x` is enclosed through
  `Core.Elementary.Exp`, and `tanh x = 2σ(2x) − 1` is proved.
- A margin between class scores is one more node, so the kind also shows robustness to a
  bounded perturbation of an input. Work is linear in the number of weights.
- Python: `graph_bounds`, `graph_eval` and `net_graph_bounds_certificate`.
- New example `examples/python/residual_cnn.py`: a small residual CNN, robust within 1/100 of
  an image.
- New example `examples/python/softmax_classifier.py`: a tanh-sigmoid-softmax classifier whose
  class 0 probability stays above 0.973 under a measurement error of 1/20.
