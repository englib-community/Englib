- **ONNX files read by the checker** (`onnx-vnnlib-proof`): the certificate names the ONNX files of one or
  several networks and a VNN-LIB file, with their SHA-256, and a proof that no input meets the query.
  Nothing between the files and the verdict has to be trusted. `Englib.Core.NeuralNet.OnnxFile` reads the
  wire format of Protocol Buffers and 29 operators (operator sets 7 to 28), and refuses anything else by the
  name of the operator and of the attribute; the weights have the exact values of their bytes
  (`floats_spec`). `Englib.Core.NeuralNet.Onnx` gives the operators their meaning over the real numbers
  (Gemm, Conv with strides, dilations, groups and padding, broadcasting, pooling, …) and proves that the
  network graphs of the checks compute it (`run_eq`), also with several networks side by side
  (`graphOf_eval`). `Englib.Core.NeuralNet.GraphVnnlib` proves the step from the assertions to the proof
  trees over the real numbers (`unsat_sound`).
- **VNN-LIB 2.0** (arXiv:2605.07451): networks declared in the query, several inputs and outputs, inner tensors,
  `equal-to` and `isomorphic-to`. Two networks that read the same input are bounded together. A query on
  floating-point types gets the verdict `unsat-over-reals`.
- Producer `onnx_vnnlib_proof_certificate`, with a search that halves the box of the inputs, many boxes at a
  time, for networks with few inputs. Example `examples/python/onnx_vnnlib_property.py`; page
  `docs/kinds/onnx-vnnlib-proof.md`.
- A reference to a `.onnx` or `.vnnlib` file needs neither `dtype` nor `shape`: it stands for the bytes of
  the file.
