# MC/DC coverage certificates

| `kind` | Claim |
|---|---|
| `"mcdc-coverage"` | a set of test vectors reaches unique-cause modified condition/decision coverage of a Boolean decision |

Safety standards for software ask, at their higher levels, that tests show each condition of
each decision to matter. A decision such as `A and (B or C)` has three conditions. Modified
condition/decision coverage (MC/DC) holds when, for each condition, two tests differ in that
condition and in no other, and give different outcomes: the condition alone changed the outcome.

An `mcdc-coverage` certificate gives:
- `conditions`, the names of the conditions;
- `decision`, a condition name, `true` or `false`, `{"not": d}`, `{"and": [d, ...]}`,
  `{"or": [d, ...]}` or `{"xor": [d, d]}`;
- `tests`, the test vectors: each gives `true` or `false` for every condition;
- `pairs`, for each condition, the numbers (from 0) of the two tests of its independence pair.

The checker evaluates the decision on the two tests itself, and refuses a pair that differs in
another condition, or does not differ in its own, or gives the same outcome. A solver or a test tool
may choose the pairs; it is never trusted.

**What it proves**:
- for each condition, its two tests differ in it alone and the decision has a different outcome;
- therefore each condition takes both values and the decision takes both outcomes in the tests.

**What it does not prove**: that the decision written here is the one in the code as compiled
(short circuits, repeated occurrences of a condition, macros), that the tests were run and passed
with these values, or that other structural coverage (statements, entry and exit points) is
reached. Only the unique-cause form is checked: the masking and short-circuit forms, which allow
more test sets, are not. A condition that occurs twice in a decision is one condition here.

**Report.** On a pass: the number of conditions and tests and the pair of each condition. On a
fail, each condition without a pair: `"B": tests 0 and 2 also differ in "C"; "A": tests 0 and 1
give the same outcome (false)`.

Schema: [`schemas/mcdc-coverage.schema.json`](../../schemas/mcdc-coverage.schema.json);
definitions: `Englib/Practice/McDc.lean`, `Englib/Cert/Practice/McDc.lean`.
