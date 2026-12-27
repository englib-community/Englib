- **Fixed: a proof about the wrong formula** (`englib.robust`, `englib.within` and `englib.root`, also in 0.9.4). A
  comparison with `==` or `!=` on an input, such as `if x == 3:`, was read as if the inputs were never equal, without
  a word: the certificate was right, but about a formula without that branch. **If your formulas have such a
  comparison, check them again.** Other comparisons (`<`, `min`, `max`) were refused, and are not concerned. A
  comparison now needs one answer on the whole ranges, or raises an error that names the line.
- Constants of the type `np.float64` work again with numpy 2 in formulas. `x ** 0.25`, `abs`, `np.minimum`, `np.maximum`
  and `np.hypot` work.
