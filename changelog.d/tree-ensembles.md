- **New kind `tree-ensemble-proof`** (`Englib.Core.TreeEnsemble`): what a decision tree, a random forest or a
  gradient-boosted ensemble does for every input of a box, with missing values if they may occur. It proves linear
  claims on the outputs, one output always above another ("class A always wins"), and trends ("raising input `j`
  never lowers the output"), for exact sums or for the sums as a program computes them in `binary32` or `binary64`.
  `Cert.VerifiedTreeEnsemble.claims_hold`, `above_holds`, `trends_hold`, `trends_run`.
- The proof of a claim is a tree of splits of the box. A trend is proved one threshold at a time, with only the
  trees that test it; when each tree follows the trend, as with monotone constraints, no proof is needed and the
  trend also holds after rounding (`trends_monotone`).
- Python: `read_xgboost` and `read_lightgbm` read the model files of the two libraries (without needing them),
  `tree_ensemble_bound` finds the largest output in a box, `tree_ensemble_proof_certificate` writes the
  certificate or raises `TreeCounterexample` with an input that breaks the claim. Example:
  `examples/python/tree_ensemble.py`.
