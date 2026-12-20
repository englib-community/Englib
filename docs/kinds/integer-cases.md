# Integer case tables: no gap, no overlap

| `kind` | Claim |
|---|---|
| `"integer-cases"` | a table of cases over integer variables has exactly one case at every point of its domain |

A rule written as cases (`temperature ≤ 4`: cold; `5 ≤ temperature ≤ 60`: normal; above:
hot), or the branches of code over integer variables, must cover every input once: a gap leaves
an input without a decision, an overlap leaves two. Over the integers, `x ≤ 4` and `x ≥ 5` leave
no gap, which [`formula-cases`](formula-cases.md), over the reals, would refuse.

The certificate gives `variables` with their ranges (the domain; as for
[`integer-ranges`](integer-ranges.md): `type`, `low` and `high`, or `values`), and `cases`, each
with a `name` and conditions `when` (a `variable` with `low`, `high` or both; all must hold; a
variable not mentioned may take any value of its range), and a tree of splits `split` that cuts
the domain into pieces. At each node of the tree, the cases that meet its piece are kept and
passed down; each leaf must keep exactly one case, which contains the whole piece. The work
follows the size of the tree and the cases kept along it, not all pairs of cases.

Proved (`Englib.IntRange.Table.check_sound`, `Englib.Cert.VerifiedIntegerCases.unique`):
**exactly one case applies at every integer point of the domain**.

A refusal gives a point: `no case applies at temperature = 61: the table has a gap`, or `cases
1 (normal) and 2 (hot) both apply at temperature = 60: they overlap`.

What it does not say: the cases are those given; that they are the rule or the code is not
checked (Englib never transcribes a code's rules: a qualified person reviews the copy). What
each case computes can be checked with `integer-ranges`, with the case's conditions as the
ranges of its inputs.

The Python producer `integer_cases_certificate` cuts the domain where the cases end; it raises
`CaseGap` or `CaseOverlap` with a point. Example: `examples/python/integer_ranges_pi.py`.

Schema: [`schemas/integer-cases.schema.json`](../../schemas/integer-cases.schema.json);
authoritative definitions: `Englib/Core/IntRange/Defs.lean`, `Englib/Core/IntRange.lean`,
`Englib/Cert/Core/IntRange.lean`.
