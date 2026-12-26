- **New kind `net-graph-deployed`** (`Englib.Core.NeuralNet.GraphDeployed`): the claims of `net-graph-proof` on the
  outputs of a network graph **as run in floating point**, for every rounding of the model and every order of
  the sums. The rounding error of each operation is carried back with the claim (`GraphProof.errCost_le`,
  `run_float`, `soundF_all`, `soundF_any`; `Cert.VerifiedGraphDeployed.holds`, `holds_any`). Python:
  `net_graph_deployed_certificate`; example `examples/python/cnn_deployed.py`.
- `net-graph-proof`: the boxes of the affine maps are computed in integers on a grid
  (`GraphProof.affineBounds`); one proof covers exact and rounded arithmetic (`GraphProof.Run`,
  `checkWith_sound`). `Rounded.neuron_errA`: the error of a row from any bound on the size of its terms.
