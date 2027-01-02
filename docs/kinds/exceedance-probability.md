# Exceedance probability certificates

| `kind` | Claim |
|---|---|
| `"exceedance-probability"` | a formula passes a limit with at most a stated probability, from inputs known as ranges with probabilities, independent or not |

A certificate of kind `exceedance-probability` gives a `formula` as for [`robust`](robust.md),
the `inputs`, each as `ranges` `lo` to `hi` with a probability `mass` (they add up to 1), a limit
`low` or `high`, whether the choices of the ranges are `independent`, and the bound `atMost`:

```json
{ "kind": "exceedance-probability",
  "formula": { "op": "add", "args": [ { "input": 0 }, { "input": 1 } ] },
  "inputs": [ { "name": "a", "ranges": [ { "lo": 0, "hi": 1, "mass": "9/10" },
                                        { "lo": 1, "hi": 3, "mass": "1/10" } ] },
              { "name": "b", "ranges": [ { "lo": 0, "hi": 1, "mass": "9/10" },
                                        { "lo": 1, "hi": 3, "mass": "1/10" } ] } ],
  "high": 5, "independent": true, "atMost": "1/100" }
```

A **cell** is one range for each input. The checker shows on which cells the formula stays within
the limits (cutting a cell up to `split` times); the others may pass them. With `independent`,
their probabilities are added up. Without, `potentials` gives a number `≥ 0` for every range of
every input, adding up to at least 1 on every cell that may pass a limit; their mean bounds the
probability. The producer finds the potentials that give the worst dependence.

At most 20 000 cells. Verdict: `probability-bounded`.

Schema:
[`schemas/exceedance-probability.schema.json`](../../schemas/exceedance-probability.schema.json);
definitions: `Englib/Core/Reliability/Exceedance.lean`,
`Englib/Cert/Core/Reliability/Exceedance.lean`. Python:
`exceedance_probability_certificate(formula=..., inputs=..., high=..., independent=...)`.

**What it proves**: in every probability model where each input lies in a range chosen with the
stated probabilities, a limit is passed with probability at most `atMost`: with independent
choices (`VerifiedExceedance.independent_le`), or for any dependence between them
(`VerifiedExceedance.dependent_le`).

**What it does not prove**: that the ranges and probabilities are right, or that the formula
describes the object. It gives no lower bound, and wide ranges give a large bound: the
probability of a cell counts in full as soon as part of it may pass.
