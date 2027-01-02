# Hypothesis test certificates

| `kind` | Claim |
|---|---|
| `"hypothesis-test"` | each supposition about an object is rejected by the measures, or consistent with them, with the departure above which a rejection is certain, or that none can show |

A certificate of kind `hypothesis-test` gives `unknowns` and `rows` as
[`linear-range`](linear-range.md) does, the names of the rows that are `hypotheses` (a square
corner, a straight wall, equal thicknesses, each within its tolerance), and `tests`:

```json
{ "kind": "hypothesis-test", "unknowns": ["a", "b"],
  "rows": [ { "name": "a", "terms": [[0, 1]], "low": 995, "high": 1005 },
            { "name": "b", "terms": [[1, 1]], "low": 1015, "high": 1025 },
            { "name": "equal", "terms": [[1, 1], [0, -1]], "low": -2, "high": 2 } ],
  "hypotheses": ["equal"],
  "tests": [ { "hypothesis": "equal",
      "rejected": { "using": [[1, 1], [0, -1]], "point": [[0, 1000], [1, 1020]] },
      "detect": [[1, 1], [0, -1]] } ] }
```

Each test is either `rejected`, with multipliers `using` of measures as `[row, multiplier]` and
a `point` that meets every measure, or `consistent`, with a point that meets the measures and the
hypothesis. It may add `detect`, multipliers of measures that add up to the expression of the
hypothesis, or `blind`, a direction of the unknowns that changes no measure.

Verdicts: `hypothesis-rejected` (at least one is), `hypotheses-consistent`.

Schema: [`schemas/hypothesis-test.schema.json`](../../schemas/hypothesis-test.schema.json);
definitions: `Englib/Cert/Core/Optimization/Hypothesis.lean`. Python:
`hypothesis_test_certificate(unknowns=..., rows=..., hypotheses=[...])`.

**What it proves**: where the measures hold, a rejected hypothesis is false
(`VerifiedHypothesisTest.rejected_sound`), and the measures do not contradict each other. With
`detect`, the two bounds that its multipliers give are `Σ |y| (high − low)` apart, so a
departure from the tolerance larger than that is rejected whatever the readings
(`forced_within`). With `blind`, the hypothesis can be off by any amount with the very same
measures (`VerifiedHypothesisTest.blind_sound`).

**What it does not prove**: that a consistent hypothesis is true: a departure below the stated
size, or any departure of a blind one, stays unseen. Each hypothesis is tested alone, so several
may each be consistent and not all hold: use [`minimal-conflict`](minimal-conflict.md) for that.
A rejection rests on the limits of the measures being right: a wrong reading can look like a
wrong hypothesis. The size given by `detect` is a sufficient one, not the smallest that could
ever show with particular readings.
