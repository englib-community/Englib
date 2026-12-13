# Formula case table certificates

| `kind` | Claim |
|---|---|
| `"formula-cases"` | a design rule written as a table of cases has no gap and no overlap; each formula is defined on its region, within limits, monotone, and the cases meet without a jump |

A `formula-cases` certificate gives `inputs` (the domain: `name`, `lo`, `hi` of each) and
`cases`: each with an optional `name`, conditions `when` (each on one `input`, by number, with a
lower end `gt` or `ge` and an upper end `lt` or `le`; all must hold), a `formula` (written as
for `robust`) and optional limits `low` and `high`. Optional claims: `monotone` (an `input`, a
`direction` `"increasing"` or `"decreasing"`, and the `cases` it is claimed for, default all)
and `joins` (two cases `between`, an `input`, the value `at` which they meet and a
`tolerance`). `split` bounds how many times ranges may be cut in two (default 12). Schema:
[`schemas/formula-cases.schema.json`](../../schemas/formula-cases.schema.json); definitions:
`Englib/Core/Formula/CaseTable.lean`, `Englib/Cert/Core/Formula/Cases.lean`.

The *region* of a case is the domain cut by its conditions, ends included.

**What it proves**:
- `VerifiedFormulaCases.unique`: **exactly one case applies at every real point of the
  domain** (no gap, no overlap). The check is exact: on each input it takes the ends of the
  conditions and the midpoints between them, and counts the cases at each combination; a
  theorem (`CaseTable.existsUnique_of_partitionOk`) shows these points stand for all the others.
- `range`: each formula has a range on its region, so no divisor range contains 0 and no square
  root or logarithm is taken of a range that goes below 0 there; `limits`: it stays within
  `low` and `high`.
- `strictMono`: each formula named strictly increases (decreases) with the input along every
  segment of its region, from the range of its derivative.
- `join`: where the two cases meet, `|f_a − f_b| ≤ tolerance` at every point of the face (both
  regions, with the input at the value given). A tolerance of 0 proves continuity there.

Evidence: that the cases and formulas are a faithful copy of the rule (Englib never transcribes
a code's rules; a qualified person reviews the copy), and that the domain covers the real cases.

**Messages** name the point or the case: `no case applies at slenderness = 0.2, imperfection =
0.2: the table has a gap`; `cases 0 (stocky) and 1 (slender) both apply at slenderness = 0.2,
…: they overlap`; `join of stocky and slender at slenderness = 0.2: the formulas differ by 1/20
(about 0.05), beyond the tolerance ± 0`.
