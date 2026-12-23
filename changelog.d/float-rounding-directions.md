- The directed roundings of IEEE 754 (toward `+∞`, `−∞` and `0`) defined like rounding to nearest
  (`Float.Dir`, `Binary.roundDirRaw`), with their error model `|fl(x) − x| ≤ 2u|x| + 2η` proved
  (`Binary.roundDirRaw_err`, `Float.rounds_roundDirRaw`). `float-error-bound` takes a `rounding`
  field; the Python producer a `rounding` argument.
