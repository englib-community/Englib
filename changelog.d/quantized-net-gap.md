- **New kind `quantized-net-gap`** (`Englib.Core.NeuralNet.QuantGap`): for every input of a box,
  the distance between a quantised network run in integer arithmetic (the layers of
  `quantized-net-bounds`), its output dequantised, and its reference network with rational
  weights (`reference`, usually the float network before quantisation), output by output (field
  `gap`). The input is quantised with the network's rounding (`inputScale`, `inputZero`,
  `inputMin`, `inputMax`); each layer has the scale of its output (`outputScales`). The checker
  propagates exact intervals and gaps, counting the quantisation of the weights, the rounding of
  each requantisation and the saturation of the clamps, and refuses an accumulator that may
  overflow. `NeuralNet.qgGaps_near`, `NeuralNet.quant_near_of_cells`, `NeuralNet.accFits_of` and
  `Cert.VerifiedQuantGap.near`. Python: `quantize_input`, `dequantized_eval`,
  `quantized_net_gap`, `quantized_net_gap_certificate` (`englib_cert.neural_net_quant_gap`);
  example `examples/python/quantized_net_gap.py`.
