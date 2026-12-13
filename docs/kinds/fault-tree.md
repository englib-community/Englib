# Fault-tree certificates

| `kind` | Claim |
|---|---|
| `"fault-tree"` | the probability of a system failure is at most a limit, from ranges for its basic events |

A `fault-tree` certificate gives the basic `events`, each with a range `[lo, hi]` for its
probability (over the same period), whether they are `independent`, the tree `top`
(`{"event": i}`, `{"and": [...]}`, `{"or": [...]}`, or `{"atLeast": k, "of": [...]}` for "at
least `k` of the inputs") and a `limit`. Schema:
[`schemas/fault-tree.schema.json`](../../schemas/fault-tree.schema.json); definitions:
`Englib/Core/Reliability/FaultTree.lean`, `Englib/Cert/Core/Reliability/FaultTree.lean`.

**What it proves**: in every probability model where the basic events have probabilities in their
ranges (and are independent, if the certificate says so), the top event's probability is at most
`limit`. A gate whose inputs share no basic event uses the product rule when the events are
independent. Every other gate uses bounds that hold whatever the dependence. **What it does not
prove**: that the tree lists every way the system can fail, or that the ranges are right.

**Single points of failure.** The report always names the basic events that cause the top event
on their own, with everything else working. Add `"singleFailure": true` to claim there are none
(the *single failure criterion*). The check then refuses a tree that has some and names them:
`one failure alone causes the top event: outlet valve sticks. Fix: give each of these a backup`.
