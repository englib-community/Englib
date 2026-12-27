- **Large networks in less memory and time** (`net-graph-proof`, `net-graph-deployed`,
  `onnx-vnnlib-proof`): rows with the same weights or the same entries share them (`Core.Share`), so a
  convolution keeps its kernel and not its expanded rows; the bounds of a convolution are found
  together for entries at the same place of the image, so that a backward pass crosses only the part of
  the image that they see; and arrays of fractions are read straight into numbers. The answers are the
  same.
