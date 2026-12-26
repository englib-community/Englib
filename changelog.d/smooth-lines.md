- `net-graph-proof`, `net-graph-deployed`: **lines for the sigmoid and tanh** (`Englib.Core.NeuralNet.SmoothLine`:
  `sigConst_le`, `sigLines_mem`, `tanhLines_mem`), computed again at each split and in each narrowed box. The
  producer splits them, and halves the input box of networks with few inputs. The cases of a proof are checked on
  several cores.
- `Englib.Core.Elementary.ExpInt`: bounds of `e^q` in integer arithmetic, within about `10⁻²⁷` of the value
  (`expLo_le`, `le_expHi`), used by every kind on network graphs.
