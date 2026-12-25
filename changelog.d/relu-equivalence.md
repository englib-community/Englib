- **`relu-equivalence`**: a new kind bounding, for every input of a box, the distance between
  the outputs of two ReLU networks of the same shape in exact arithmetic (fields `layers`,
  `layers2`, `gap`): a network and its pruned copy, its copy with rounded weights, or its
  rewriting by an exporter. A layer of the first network may have an affine map per output
  (`scale`, `shift`: a batch normalisation at inference), which the checker fuses exactly, so the
  fusion of a normalisation into a dense layer is proved with gap 0. `NeuralNet.eval_near_gapsE`,
  `NeuralNet.evalP_eq_eval`, `NeuralNet.evalP_near_of_cellsE` (`Englib.Core.NeuralNet.Equiv`)
  and `Cert.VerifiedReluEquivalence.near`. Python: `relu_equivalence`,
  `relu_equivalence_certificate`, `prune_layers`, `round_layers`, `batch_norm_affine`,
  `fuse_layers` (`englib_cert.neural_net_equiv`); example `examples/python/relu_equivalence.py`.
