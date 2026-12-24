- **New kind `net-graph-slopes`** (`Englib.Core.NeuralNet.Slope`): monotonicity and Lipschitz
  bounds of network graphs over a box. Interval bounds on the slopes (difference quotients) are
  propagated through affine maps, sums, ReLU, leaky ReLU, sigmoid, tanh and max pooling.
- Proved: for any two real inputs of the box, each output changes by a sum of slopes within the
  computed intervals times the changes of the inputs. The sigmoid's slope of at most 1/4 is
  proved by the mean value theorem.
- Python: `graph_slopes` and `net_graph_slopes_certificate`.
- New example `examples/python/monotone_surrogate.py`: a heat-loss surrogate that grows with
  the temperature difference and the wind and falls with the insulation thickness.
