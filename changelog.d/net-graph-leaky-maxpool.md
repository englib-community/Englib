- **Network graphs: leaky ReLU of any slope, max pooling over groups** (`net-graph-bounds`,
  `net-graph-slopes`). `leakyRelu` now takes any fraction as `slope`: above 1 it is still
  increasing; below 0 (a learned parametric slope, or `|x|` for −1) it is not monotone, and is
  bounded by its least value, at an end or at its kink 0, and its greatest, at an end
  (`NeuralNet.leakyLo`, `NeuralNet.leakyHi`, proved by `NeuralNet.leaky_mem`); its slopes lie
  between the slope and 1 (`NeuralNet.leaky_slope`, any slope). New operations: `maxpool`, the
  maximum over each of the given `groups` of indices of its input (pooling of any shape, or the
  maximum of several entries), and `globalMaxPool`, the maximum of each of `channels` equal
  blocks. Old certificates keep their meaning and their bounds.
- Python: `graph_bounds`, `graph_eval`, `graph_slopes` read the new operations and slopes.
  Example: `examples/python/leaky_maxpool_graph.py`.
