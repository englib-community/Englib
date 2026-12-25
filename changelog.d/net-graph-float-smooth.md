- **Smooth activations in floating point with a declared library accuracy**
  (`net-graph-float-bounds`, new optional field `library`: `exp`, `sigmoid`, `tanh`,
  `subtractMax`). The sigmoid (`1 / (1 + e^(−x))` or a library sigmoid), tanh and softmax
  (largest input subtracted, exponentials summed in any order, each divided by the sum) are
  accepted when the certificate declares the accuracy of the library's functions, in unit
  roundoffs of `format`; without it they are refused as before. Proved: every input in the box
  gives outputs in the claimed box **if the library meets the declared accuracy**, an
  assumption that is part of the model and that the report states (`NeuralNet.Lib`,
  `NeuralNet.sig_bound`, `NeuralNet.tanh_bound`, `NeuralNet.soft_mem`). The Lean functions and
  theorems of `Core.NeuralNet.GraphFloat` take the library as a new argument.
- Python: `library` argument of `graph_float_bounds`, `graph_float_eval` and
  `net_graph_float_bounds_certificate`; example `examples/python/softmax_classifier_float.py`
  (a small classifier with a softmax in binary32).
