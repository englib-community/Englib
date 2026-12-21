# Variety reduction certificates

| `kind` | Claim |
|---|---|
| `"variety-reduction"` | a few part types serve every use, and no choice of as many types is cheaper by more than a proved gap |

A `variety-reduction` certificate lists candidate part `types` (a value for every one of the
`properties`, a `unitCost` per part and a `typeCost` for keeping the type at all), `rules` (a
property compared with a need: `atLeast`, `atMost` or `equal`), and `uses` (a `quantity` and a
`need` for every rule). It gives the types kept (`chosen`, at most `maxTypes`), the type of
every use (`assign`), and a dual certificate: a price for every use (`prices`) and a
`typePrice`. Schema:
[`schemas/variety-reduction.schema.json`](../../schemas/variety-reduction.schema.json);
definitions: `Englib/Core/VarietyReduction.lean`, `Englib/Cert/Core/VarietyReduction.lean`.

**What it proves**: every use gets a kept type that meets all its rules
(`VerifiedVarietyReduction.served`), at most `maxTypes` types are kept (`card_le`), and no
choice of at most `maxTypes` types costs less than `∑ prices − maxTypes × typePrice`
(`lower_le`, weak duality of the linear relaxation). The checker reports the cost and the gap,
however the types were chosen.

**Tolerances on extra cost** (optional, together): `lightest` (a cheapest type per part of every
use), `perUseTolerance` and `totalTolerance`. The checker verifies that each lightest type may
serve its use and no allowed type is cheaper per part, that quantities are not negative, that
no use costs more above its lightest type than `perUseTolerance` times the parts cost of the
lightest design, and that all uses together cost at most `totalTolerance` times it more
(`VerifiedVarietyReduction.within_tolerance`); the lightest design is the cheapest in parts
(`light_le`). A per-use share of the whole lightest design, not of the use's own cost, lets a
rare use take a clearly stronger type. The shares are the project's choice (the Python defaults,
1 % and 3 %, are not from a standard). The lower bound ignores the tolerances, so the gap it
gives is on the safe side.

In the bolt example (`examples/python/variety_reduction.py`), 134 kinds come down to 62 within
1 % and 3 %, within 1.1 % of the cheapest choice of 62; without the tolerances 40 kinds would
do, with about 9 % more spent on parts.

Not checked: that the rules are the right ones (that a stronger or longer part may replace
another in that use, its fit, weight and stiffness), and the costs, in particular the cost of
keeping a type, which is the user's estimate; that fewer types reduce mistakes is not proved.
For frames, `Frame.StrengthOK.mono` proves that stronger members pass a strength check that
weaker ones passed, under the same forces.
