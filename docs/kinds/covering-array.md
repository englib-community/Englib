# Tests that hold every combination of a few options

| `kind` | Claim |
|---|---|
| `"covering-array"` | every combination of levels of any `strength` factors is in at least one test, or is impossible because of the forbidden combinations |

A product with seven options can have hundreds of configurations, a program with twenty settings millions. They
cannot all be tested. But many failures need only one or two particular options together, and a few tests can
hold **every pair** of options, or every three: a list of about fifteen instead of several hundred. Such a list
is a *covering array*. To find a short one is hard; to check it is easy, and this kind does so. It names what is
missing.

The report NIST SP 800-142 found in the systems it studied that most failures were caused by one or two
parameters, and fewer and fewer by three or more; none needed more than six. This is an observation on those
systems, not a law: choose the strength for the harm that a missed failure would do.

## Combinations that cannot be tested

Some configurations do not exist: this board has no radio. A test may not have a **forbidden** combination, and the
checker refuses a plan with one. But the forbidden combinations also exclude others that nobody wrote down: if the
board C has no radio, and an update over the air needs a radio, then board C with updates over the air is
**impossible**. No plan can have this pair, and a plan that simply leaves it out looks the same as a plan that forgot
it. So each combination that no test has must be one of these:

* it holds a forbidden combination;
* it holds one of the list `impossible`, each with its proof: one factor (`because`) such that with each of its levels
  the combination becomes a forbidden one, or one shown impossible before it;
* it is in the list `notCovered`: the plan does not cover it, and says so. The verdict repeats it.

Anything else is refused, with the first missing combinations and their number.

## The certificate

```json
{ "kind": "covering-array", "strength": 2,
  "factors": [ {"name": "os", "levels": ["Linux", "macOS", "Windows"]},
               {"name": "browser", "levels": ["Firefox", "Safari"]},
               {"name": "screen", "levels": ["small", "large"]} ],
  "forbidden": [ {"os": "Linux", "browser": "Safari"}, {"os": "Windows", "browser": "Safari"} ],
  "tests": [ ["Linux", "Firefox", "small"], ["Linux", "Firefox", "large"],
             ["macOS", "Safari", "small"], ["macOS", "Safari", "large"],
             ["macOS", "Firefox", "small"], ["Windows", "Firefox", "small"],
             ["Windows", "Firefox", "large"] ],
  "atLeast": {"factors": ["os", "screen"], "tests": 6} }
```

| Field | Meaning |
|---|---|
| `factors` | the options, each with the names of its levels; the numbers of levels may differ |
| `strength` | every combination of levels of any so many factors is wanted: 2 for pairs |
| `tests` | the level of each factor in each test |
| `forbidden` | combinations of any number of factors that no test may have |
| `impossible`, `notCovered` | see above |
| `atLeast` | a lower bound: every plan with the same claim needs one test for each possible combination of these factors. When it equals the number of tests, no plan is shorter; when it is lower, a shorter plan may or may not exist |

**What it proves.**

* Every combination of levels of `strength` factors is in a test, or in no permitted test at all, or holds one that is
  listed as not covered (`VerifiedCovering.covered`, `isComplete`); every test is permitted
  (`Problem.permitted_of_mem`).
* No plan of permitted tests with every possible combination has fewer tests than `atLeast` (`le_length`).

**What it does not prove.**

* That the product has no failure. A failure that needs one more option than the strength may be missed, and a test
  finds a failure only if someone, or something, sees that the result is wrong.
* That the list of factors is right. A factor left out, a level left out, or a value that is not the same for all
  members of its level (a range of temperatures, "other browsers") can hide a failure.
* That a failure is caused by the combination under which it was found: other combinations share the test.
* Anything about how large an effect is. For quantities, and for which settings matter, see
  [`design-of-experiments`](design-of-experiments.md).

**Work.** For `k` factors, strength `t` and `N` tests, the checker looks at each of the "`k` choose `t`" sets of
factors, and in each at every test and every combination. With 20 factors of 4 levels, 100 tests and strength 2 this is
22,000 steps; with 100 factors, 1000 tests and strength 3, 170 million. It grows about as `k` to the power `t`: the
checker refuses more than a thousand million steps, and says how many the certificate asks for. The search of
the producer is slower than the check, by far.

The Python functions are `covering_plan` (a simple search: one test at a time, the best of a few tries; good, not
the shortest) and `covering_certificate`, which names the missing combinations of an existing plan (`CoveringGap`).
Example:
[`examples/python/covering_configurations.py`](../../examples/python/covering_configurations.py), with invented data.

On the method: D. R. Kuhn, R. N. Kacker, Y. Lei, *Practical Combinatorial Testing*, NIST Special Publication 800-142
(2010), <https://doi.org/10.6028/NIST.SP.800-142>. Its figure 8, a plan of 9 configurations with a constraint, lacks
two pairs as printed (RHL with AMD, RHL with Sybase); this checker names them, and accepts the plan with one more
test (`Tests/Covering.lean`).

Schema:
[`schemas/covering-array.schema.json`](../../schemas/covering-array.schema.json);
authoritative definitions: `Englib/Core/Experiment/Covering.lean`, `Englib/Cert/Core/Experiment/Covering.lean`.
