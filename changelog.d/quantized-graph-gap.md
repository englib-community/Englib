- **`quantized-net-gap`: integer networks with convolutions.** A certificate may now have `nodes`, the integer
  network graph of `quantized-graph-proof`, in place of `layers`, with the original network and the scales of the
  tensors that both compute. The checker bounds the gap between the two at every real input of a box, with the
  rounding of the input and of each requantisation, saturation, average pooling and additions with different
  scales (`QuantGapGraph.near`). `margins` bound what one class gains on another: where the original prefers a
  class by more, so does the integer network (`QuantGapGraph.lt_of_margin`), to be combined with
  `net-graph-proof`. Old certificates are unchanged. Python: `quantized_graph_gap_certificate`,
  `quantized_graph_gap`; `quantize_graph` also gives the `reference` and the `tensors`.
- **`quantized-graph-proof`: the rounding rules compared with the runtimes**, ONNX Runtime 1.20.1, TensorFlow Lite 2.18.0,
  LiteRT 1.2.0 and CMSIS-NN 7.0.0, on an x86-64 processor. All rules agree with the reference kernels that they
  describe. New rule `litert-xnnpack-float32-2.18`, for the kernels that LiteRT uses by default, which do not round
  as the reference ones do. The page of the kind lists what agrees and what does not.
