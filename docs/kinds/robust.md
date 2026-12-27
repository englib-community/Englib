# Robust check certificates

| `kind` | Claim |
|---|---|
| `"robust"` | a design formula stays within limits for every value of its inputs in their ranges |

A `robust` certificate gives:

- a `formula`: a tree of inputs, numbers and the operations `add`, `sub`, `mul`, `div`, `neg`,
  `pow`, `sqrt`, `exp`, `log`, `sin`, `cos`, `atan` and `asin` (angles in radians), `min` and `max`
  (of two values), `abs`, the number `{"op": "pi"}`, and
  tables `{"op": "table", "args": [a], "points": [[x, y], ...]}` read by linear interpolation (the
  `x` must increase, and the range of `a` must lie within the table), and tables of two inputs
  `{"op": "table2", "args": [a, b], "rows": [{"at": y, "points": [[x, z], ...]}, ...]}`: each
  row sits at one value `y` of `b` and is read at `a`; between two rows the value is read on the
  straight line between them (the `y` must increase, and the ranges of `a` and `b` must lie within
  the table), and curve tables `{"op": "curve", "args": [a], "points": [[x, y, slope], ...]}`
  read on a smooth curve: between two points, the cubic that has the given values and slopes at
  both ends (the `x` must increase, and the range of `a` must lie within the table), and curve
  tables of two inputs `{"op": "curve2", "args": [a, b], "rows": [{"at": y, "points": [[x, z,
  slope along x], ...], "ySlopes": [[x, slope along y, its slope along x], ...]}, ...]}`: each row
  is a curve along `x` (read at `a`), and between two rows the value follows the cubic along `y`
  that has the rows' values and slopes along `y` at both ends (at least two rows; the ranges of
  `a` and `b` must lie within the table, as for `table2`);
- the `inputs`, each with its range `lo` to `hi`;
- the limits `low`, `high` or both;
- optionally `split`: how many times the checker may cut the ranges in half (default 12).

In Python, build the formula with `inp(i)`, the usual operators, `sqrt`, `exp`, `log`, `sin`,
`cos`, `tan`, `atan`, `asin`, `acos`, `abs`, `minimum`, `maximum`, `clip`, `PI` and
`table(f, points)`. Schema:
[`schemas/robust.schema.json`](../../schemas/robust.schema.json).

**What it proves**: for every real value of the inputs in their ranges, the formula stays within
the limits. The checker works out a range for the formula with exact fractions. If that range is
too wide, it tries a second range: the value at the centre of the box, plus each input's slope
range times how far that input can move from the centre (the mean-value form). It keeps the
overlap of the two. If that is still too wide, it cuts an input range in half (the one whose cut
narrows the result most) and checks each piece, up to 4096 pieces.

**Where the formula is defined.** A check that passes also shows that the formula has a value at every
point of the ranges: no divisor is 0, no square root is taken of a negative number, no logarithm of a
number that is not above 0, and no table is read outside its points (`VerifiedRobust.defined`). The
bounds on the whole ranges may be too wide to show this: in `√(φ² − λ²)`, `φ²` and `λ²` are bounded
apart, so the difference may look negative. The checker then cuts the input that narrows this
difference most, until every piece is fine. It refuses the certificate if some piece is not.
Two limits remain. If the argument reaches exactly 0 inside the ranges, as in `√(x² − 2 x y + y²)` at
`x = y`, no cut helps: write `abs(x − y)`. The same holds for an argument that reaches exactly the end
of a table: make the table a little longer. And `root`, `equations`, `measurement-uncertainty` and
`formula-cases` still need a value on the whole ranges, without cuts.

**Corners.** `min`, `max` and `abs` have no derivative at their corner. The checker uses the slope
between two points instead: on one side of the corner that of the active part, and across it a range
that spans both parts. So everything that works with slopes also works with them.

Before it cuts, the checker fixes some inputs at one end of their range. If the formula only rises
as an input grows, its lowest value has that input at the low end, so the input is fixed there
(and the other way round for the highest value). To see that the formula only rises, the checker
looks at the sign of its slope. For a positive formula it also looks at the slope of its
logarithm, where products become sums: `x e^(−x y)` becomes `log x − x y`. The two parts of a
product then no longer hide each other, so the sign is often clear when the plain slope's range
is not. An even power such as `(k − m w²)²` is never given a range below 0.

**Margins** (`"margins": true`). After the check passes, the checker also says:

- how far the result stays from each limit;
- how far each input range can grow, one at a time, before a limit is reached;
- which inputs change the result most over their range, biggest first.

Each margin is checked again, like the main claim (`RobustMargins.holds`). The effect of each
input comes from its slope range (`RobustMargins.slope`). Example:
`examples/python/robust_margins_beam.py`.

**When the check fails**, the checker says what to change. It gives the worst point it finds
that breaks a limit, then the smallest change of one input range that passes the check, for
example: `keep height m at 0.0578 or more (now down to 0.04)`. Each fix it names passed the same check, but it is only a suggestion: the engineer
decides.
