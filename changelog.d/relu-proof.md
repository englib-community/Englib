- New kind `relu-proof`: a linear property of the output of a ReLU network over a box of inputs,
  proved by case splits on neurons with Farkas multipliers at the leaves (the proofs of Reluplex
  and Marabou, Isac et al. FMCAD 2022). Complete where `relu-bounds` is only sound; the Python
  producer `relu_proof_certificate` searches for the tree. Theorem
  `Englib.NeuralNet.Farkas.sound`.
