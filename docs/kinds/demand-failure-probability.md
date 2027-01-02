# Demand failure probability certificates

| `kind` | Claim |
|---|---|
| `"demand-failure-probability"` | a safety function of redundant channels, proof-tested at intervals, is on average down with at most, or more than, a stated probability |

A certificate of kind `demand-failure-probability` gives the `groups` of equal channels the function
needs, all of them. A group has `channels`, of which `needed` must work; dangerous failures per hour
that only the proof test finds (`undetected`) and that diagnostics report (`detected`); the fractions
of each that strike all channels together (`beta`, `betaDetected`); the hours between tests
(`testInterval`), to `repair` after a test and to `restore` after a diagnostic. It claims either
`atMost` or `moreThan`:

```json
{ "kind": "demand-failure-probability",
  "groups": [ { "name": "pressure sensors", "channels": 3, "needed": 2,
                "undetected": "1/500000", "beta": "1/10", "testInterval": 8760, "repair": 8 } ],
  "atMost": "1/500" }
```

**The model.** A channel on its own is down at time `t` after a test with probability at most
`a t + b`: `a` is the rate of its own undetected failures, `b` what repair and restoration add. A
group is down when `channels − needed + 1` channels are, or a common failure has struck. The checker
integrates these bounds over the test interval exactly, and adds the groups up. From below it counts
undetected failures only and takes the worst group, so a claim `moreThan` does not need the groups to
be independent.

Verdicts: `probability-bounded`, or `probability-too-high`.

Schema:
[`schemas/demand-failure-probability.schema.json`](../../schemas/demand-failure-probability.schema.json);
definitions: `Englib/Core/Reliability/ProofTest.lean`,
`Englib/Cert/Core/Reliability/ProofTest.lean`. Python: `channel_group`,
`demand_failure_certificate(groups, at_most=..., more_than=...)`.

**What it proves**: under the model above, the average of the probability of being down over a test
interval is within the claimed side of the value (`ProofTest.Group.average_le`,
`ProofTest.Group.le_average`, `VerifiedProofTest.sum_average_le`,
`VerifiedProofTest.exists_lt_average`).

**What it does not prove**: that the rates and common fractions are those of the equipment, that the
proof test finds every failure, that rates stay constant as parts age, or that software and design
faults are absent. It does not state that any safety integrity level is reached: a standard asks for
much more than this probability. The β-factor way of counting common causes is the usual one, for
example in IEC 61508-6 and in NUREG/CR-5485; the bounds here are proved from the model and are not a
copy of either document's formulas.
