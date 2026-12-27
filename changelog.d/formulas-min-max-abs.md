- **`min`, `max` and `abs` in formulas** (`robust`, `formula-cases`, `design-code`, `root`, `equations`, `measurement-uncertainty`,
  trajectories): new operations with exact ranges, and slopes that hold across the corner. From Python, write `min`,
  `max`, `abs`, `np.clip`, `np.minimum` or `np.maximum` as usual, for all ranges. A formula with `abs`, `np.minimum` or
  `np.maximum` is read differently now, so a stored proof about it has to be made again (`englib prove`).
- **`robust` cuts the ranges where a root, a divisor or a logarithm looks undefined**, first the input that causes it. So
  buckling curves with `sqrt(phi**2 - lam**2)` are proved for wide ranges. New theorem `VerifiedRobust.defined`: an
  accepted formula has a value at **every** real point of the ranges.
- Fixed: `robust` could accept a formula that reads a `curve` table outside its points for some inputs, when the result
  only rises or only falls there. The certificate is now refused. In rare cases a correct one is refused too: when the
  argument reaches exactly the end of a `curve` table and its range is not exact. A slightly longer table helps. Also
  refused: an operation with too many arguments,
  such as `add` with three (the third was ignored).
- `formula-cases`: a claim that a formula rises or falls also works with tables, `min`, `max` and `abs`.
