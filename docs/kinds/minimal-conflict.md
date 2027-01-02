# Minimal conflict certificates

| `kind` | Claim |
|---|---|
| `"minimal-conflict"` | named sets of limits that cannot all hold, none of which has a member to spare, and limits to drop so that the others do |

A certificate of kind `minimal-conflict` gives `unknowns` and `rows` as
[`linear-range`](linear-range.md) does, the names of those that are `assumptions` (a square
corner, equal thicknesses) and not measures, the `conflicts`, and optionally a `repair`:

```json
{ "kind": "minimal-conflict", "unknowns": ["a"],
  "rows": [ { "name": "first", "terms": [[0, 1]], "low": 995, "high": 1005 },
            { "name": "second", "terms": [[0, 1]], "low": 1010, "high": 1020 } ],
  "conflicts": [ { "using": [[1, 1], [0, -1]],
      "without": [ { "row": 1, "point": [[0, 1000]] }, { "row": 0, "point": [[0, 1015]] } ] } ],
  "repair": { "dropped": ["second"], "point": [[0, 1000]] } }
```

Each conflict has `using`, multipliers of rows as `[row, multiplier]` that add up to nothing
with a least value above 0, and `without`, for each of these rows a point that meets the others.
Points list the unknowns that are not zero.

Schema: [`schemas/minimal-conflict.schema.json`](../../schemas/minimal-conflict.schema.json);
definitions: `Englib/Cert/Core/Optimization/Conflict.lean`. Python:
`minimal_conflict_certificate(unknowns=..., rows=..., assumptions=...)` finds the conflicts and
the repair.

**What it proves**: no values of the unknowns meet all the rows of a conflict, and for each of
its rows some values meet all the others (`VerifiedMinimalConflict.sound`); the point of the
repair meets every row that is not dropped.

**What it does not prove**: which row of a conflict is wrong: a wrong measure, a wrong
assumption and a wrong model look the same. The conflicts listed need not be all there are, and
the repair is one way to restore agreement, not the only one nor always the smallest. Only linear
limits: distances that involve angles are not.
