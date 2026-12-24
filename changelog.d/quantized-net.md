- **New kind `quantized-net-bounds`** (`Englib.Core.NeuralNet.Quantized`): output bounds for an
  8-bit quantised network run in integer arithmetic. It covers zero points, fixed-point
  multipliers per row and fused ReLU clamps, with six rounding rules (`QRound`).
- Integer arithmetic is exact, so the bounds are about the deployed network. The checker also
  refuses an accumulator that may overflow its bits (32 by default), in any order of its sum.
- Python: `quantize_layer`, `quantized_bounds`, `quantized_eval` and
  `quantized_net_bounds_certificate`.
- New example `examples/python/quantized_net.py`: an int8 network 2-32-32-1. Refused: a tighter
  claim, and 16-bit accumulators.
