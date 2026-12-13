# Root certificates

| `kind` | Claim |
|---|---|
| `"root"` | an equation has a solution in a given range, for every value of the other inputs |

A `root` certificate gives a `formula` and `inputs` as for `robust`, and the number of the `unknown` input. The range of the unknown is where the solution lies. With `"unique": true` the checker also proves that the root is the only one in that range. Schema:
[`schemas/root.schema.json`](../../schemas/root.schema.json).

**What it proves**: the formula has opposite signs at the two ends of the unknown range, for every value of the other inputs, and it is continuous in between, so it is 0 somewhere in the range (the intermediate value theorem). With `"unique": true`: the checker works out the slope of the formula in the unknown and a range for it on the whole box, first as a derivative and, if that fails (for example with a table), as the rise over run between any two points; if that range stays above 0 or below 0, the formula only grows or only falls, so the root is the only one in the range. If the range is too wide, the checker cuts the box in half again and again (up to `split` times, default 12, so at most 4096 pieces) and checks the sign on every piece; each piece must show the same sign. A root outside the range is not ruled out.
