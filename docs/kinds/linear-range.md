# Linear range certificates

| `kind` | Claim |
|---|---|
| `"linear-range"` | what limits on linear expressions force on other expressions, and the smallest mistake in one limit that is certain to show |

Measures with their tolerances, and conditions such as "these two walls have one thickness",
limit linear expressions of unknowns that have no sign. A certificate of kind `linear-range`
gives the `unknowns`, the `rows` (each with a `name`, its `terms` as `[unknown, coefficient]` and
a `low`, a `high` or both), a `point` that meets every row, and the claimed `ranges`:

```json
{ "kind": "linear-range", "unknowns": ["a", "b"],
  "rows": [ { "name": "a", "terms": [[0, 1]], "low": 995, "high": 1005 },
            { "name": "b", "terms": [[1, 1]], "low": 1995, "high": 2005 },
            { "name": "overall", "terms": [[0, 1], [1, 1]], "low": 2990, "high": 3000 } ],
  "point": [1000, 1998],
  "ranges": [ { "row": "overall", "low": 2990, "lowFrom": [[0, 1], [1, 1]],
                "high": 3010, "highFrom": [[0, 1], [1, 1]] } ] }
```

A range for a `row` is proved without that row: it is what the other rows force on the same
expression, and the report adds the smallest mistake in that measure that is certain to
conflict with them (here 30). A range for an expression, `"of": [[unknown, coefficient], …]`,
may use every row. `lowFrom` and `highFrom` are the multipliers, as `[row, multiplier]`: the
rows times their multipliers add up to the expression, a positive multiplier using the limit on
the side of the bound and a negative one the other.

Schema: [`schemas/linear-range.schema.json`](../../schemas/linear-range.schema.json);
definitions: `Englib/Core/Optimization/LinearRange.lean`,
`Englib/Cert/Core/Optimization/LinearRange.lean`. Python:
`linear_range_certificate(unknowns=..., rows=..., ranges=...)` solves the linear programs in
exact fractions (up to a few hundred unknowns) and names the limits that conflict, or the
expression that nothing limits.

**What it proves**: the point meets every row, so the rows do not conflict; and wherever the rows
used are met, the expression is within the claimed bounds (`VerifiedLinearRange.sound`). A
reading wrong by more than the width of the range plus the width of its own limits has limits
that lie wholly outside the range (`LinearRange.mistake_conflicts`).

**What it does not prove**: that each measure is within its stated limits and that each
assumption holds: a mistake in the rows used moves the range, and two mistakes can hide each
other. A smaller mistake may still show, or may not. Distances that involve angles are not
linear. A passing certificate says nothing about a condition that no row could contradict.
