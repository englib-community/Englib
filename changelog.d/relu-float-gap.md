- **`relu-float-gap`**: a new kind bounding, for every input of a box, the distance between a
  ReLU network run in floating point (the formats, mixed precision and flushing of
  `relu-float-bounds`, sums in any order) and the same network in exact arithmetic at the same
  input, output by output (field `gap`). The checker propagates exact intervals and gaps; ReLU
  removes the gap of a row that stays below zero. `NeuralNet.evalF_near_gaps`,
  `NeuralNet.evalF_near_of_cells` (`Englib.Core.NeuralNet.FloatGap`) and
  `Cert.VerifiedReluFloatGap.near`. Python: `relu_float_gap`, `relu_float_gap_certificate`
  (`englib_cert.neural_net_float_gap`); example `examples/python/relu_float_gap.py`.
