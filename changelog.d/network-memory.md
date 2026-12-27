- **Large networks in less memory and time** (`net-graph-proof`, `net-graph-deployed`,
  `onnx-vnnlib-proof`): rows with the same weights or the same entries share them (`Core.Share`), so a
  convolution keeps its kernel and not its expanded rows; the bounds of a convolution are found
  together for entries at the same place of the image, so that a backward pass crosses only the part of
  the image that they see; and arrays of fractions are read straight into numbers. A residual network
  with 13,312 ReLUs takes a third of the time and under 40 % of the memory. The answers are the same.
- **`relu-proof` and `vnnlib-proof` in sweeps too** (`Core.NeuralNet.ReluGraph`): a proof with backward
  bounds is first checked as that of a graph, with many bounds at once (about 40 times less time for 6 layers
  of 256 neurons); what that does not take or does not prove is checked as before, so nothing is refused.
