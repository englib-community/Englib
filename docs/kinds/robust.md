# Robust check certificates

| `kind` | Claim |
|---|---|
| `"robust"` | a design formula stays within limits for every value of its inputs in their ranges |

A `robust` certificate gives:

- a `formula`: a tree of inputs, numbers and the operations `add`, `sub`, `mul`, `div`, `neg`,
  `pow`, `sqrt`, `exp`, `log`, `sin`, `cos`, `atan` and `asin` (angles in radians), the number `{"op": "pi"}`, and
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
`cos`, `tan`, `atan`, `asin`, `acos`, `PI` and `table(f, points)`. Schema:
[`schemas/robust.schema.json`](../../schemas/robust.schema.json).

**What it proves**: for every real value of the inputs in their ranges, the formula stays within
the limits. The checker works out a range for the formula with exact fractions. If that range is
too wide, it tries a second range: the value at the centre of the box, plus each input's slope
range times how far that input can move from the centre (the mean-value form). It keeps the
overlap of the two. If that is still too wide, it cuts an input range in half (the one whose cut
narrows the result most) and checks each piece, up to 4096 pieces.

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
