- **Backward linear bounds in `relu-proof`, `vnnlib-proof` and `relu-deployed`**: two new nodes of the proof
  tree. `{"ranges": true}` narrows the intervals of all the hidden neurons; `{"backward": [...]}` closes a
  leaf from a few slopes, or none. The checker goes back through the layers in exact arithmetic, with any
  slope at each ReLU (`NeuralNet.Farkas.reluConst_le`, `backFrom_le`, `ranges_inv`). Existing certificates
  are read as before.
- **The search for these proofs uses them by default** when numpy is installed (`search="auto"`; the search by
  linear programs is `search="lp"`). On 68 properties of trained networks with up to 200 hidden neurons it
  proves all of them, where the linear programs proved 54 in 900 s each, with proofs about a hundred times
  smaller.
- **Faster checks**: the intervals at the root are computed once per network and box, and shared by the
  disjuncts of a VNN-LIB property.
