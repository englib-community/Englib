# Trace matrix certificates

| `kind` | Claim |
|---|---|
| `"trace-matrix"` | the items of a life cycle (requirements, design, code, tests) are traced in both directions: nothing is untraced, except what is declared |

Safety standards ask that what a system must do be traced down to the tests that show it, and
that nothing be in the design, the code or the tests that serves no requirement. A
`trace-matrix` certificate gives the `levels` of the life cycle from the top to the bottom (for
example system requirement, high-level requirement, low-level requirement, code, test), the `items`
and the `links`.

Each item has `id` (unique), `level` (one of `levels`) and optionally:
- `text`, the item in words;
- `derived: true`, for an item that nothing above asks for (a requirement added by the design). It
  is allowed to have no parent, and is counted in the report so that it can be handed to the
  safety assessment;
- `waiver`, a reason for an item that is not traced down;
- `status` (`passed`, `failed` or `open`), for the items of the last level. If any item has one,
  every item of the last level must be `passed`.

A link `{"from": "SR1", "to": "HR1"}` goes from an item to one of the **next** level that
implements or verifies it.

**What it proves**:
- every id is unique, every level is named in `levels`, every link joins neighbouring levels;
- every item that is not at the last level has a link down, or a waiver;
- every item that is not at the first level has a link up, or is derived;
- if statuses are given, every item of the last level has passed.

**What it does not prove**: that a link is true (the code does implement the requirement, the test
does verify it), that the items are all the right ones, or that a derived item or a waiver is
justified. These stay under "evidence still needed".

**Report.** On a pass: the number of items per level, of derived items and of waivers. On a fail,
every problem: `"HR2" (high-level requirement) is not traced down: no link, and no waiver;
"T3" (test) has no parent: it is not traced up, and not marked derived`.

Schema: [`schemas/trace-matrix.schema.json`](../../schemas/trace-matrix.schema.json); definitions:
`Englib/Practice/TraceMatrix.lean`, `Englib/Cert/Practice/TraceMatrix.lean`.
