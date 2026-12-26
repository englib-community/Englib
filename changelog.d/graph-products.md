- **Products of two variables in network graphs** (`net-graph-proof`, `net-graph-deployed`,
  `net-graph-bounds`, `net-graph-float-bounds`, `net-graph-slopes`, `neural-loop`): new operations `mul`,
  `square`, `exp`, `reciprocal`, `sin`, `cos`, and `softmax` by rows (`row`). A product is bounded by a
  plane with any slopes, its constant computed by the checker at the corners of the box. This opens small
  attention blocks (`matmul_nodes` writes a matrix product of two nodes), polynomial models and
  nonlinear plants. Examples: `attention_proof.py`, `pendulum_sine.py`.
- **A softmax is no longer known by its range only**: `net-graph-proof` and `net-graph-deployed` replace it
  by planes where the proof asks for it. For a network as run, a new theorem bounds how far the computed
  softmax is from the exact one (`SoftmaxError.softF_err`).
