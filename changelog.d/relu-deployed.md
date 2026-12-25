- **New kind `relu-deployed`** (`Englib.Core.NeuralNet.Deployed`): linear claims on the outputs of a ReLU
  network **as it runs**, in floating point (any order of the sums) or in integers, for every input of
  a box. One certificate holds the proof tree of `relu-proof` and the gaps of `relu-float-gap` or
  `quantized-net-gap`; the checker lowers each bound by the gaps and proves the stricter claim on the
  exact network. `NeuralNet.Deployed.claims_of_near`, `Cert.VerifiedReluDeployed.holds`, `holds_any`.
  Python: `relu_deployed_certificate`; example `examples/python/deployed_network.py`.
