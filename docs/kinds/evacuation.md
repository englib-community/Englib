# Evacuation certificates

| `kind` | Claim |
|---|---|
| `"evacuation"` | a schedule takes everyone in a building to a place of safety within a number of steps, within the time available |

An `evacuation` certificate gives the building as a network: `spaces` (rooms, corridors, stair
landings, places of safety), each with a unique `name`, the `people` in it at the start, an
optional `capacity` (most people it may hold) and `exit` (a place of safety); and one-way
`links` (doors, corridor and stair sections), each `from` a space `to` another, with a
`capacity` (most people entering it in one step) and a `delay` (steps to go through it, at
least 1). It gives the length of a `step` and the time `available`, in seconds, and the schedule:
`flows`, one row per step, the people entering each link during that step. Schema:
[`schemas/evacuation.schema.json`](../../schemas/evacuation.schema.json); definitions:
`Englib/Civil/Evacuation.lean`, `Englib/Cert/Civil/Evacuation.lean`.

The checker follows the people step by step. **What it proves**
(`VerifiedEvacuation.evacuates`): every flow is between 0 and its link's capacity; nobody
leaves a space who is not in it at the start of the step; no space holds more than its
capacity at any time; nobody is still inside a link after the last step; after the last step
only places of safety hold people; and the steps fit in the time available. The places of
safety then hold everyone who was inside at the start (`VerifiedEvacuation.evacuated`).

Not checked: the capacities and delays, which come from the widths and lengths of the links, a
specific flow and a walking speed (cite the code that applies, by issuer, edition and clause, or
the project's choice); the time available, which comes from fire models and tenability limits
(evidence); pre-movement time, behaviour and merging of flows beyond the capacities. People are
a fluid: flows may be fractions of a person. A schedule shows that the time needed in the model
is at most its number of steps; it is not shown to be the least.
