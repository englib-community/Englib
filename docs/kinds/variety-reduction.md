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
however the types were chosen. In the bolt example
(`examples/python/variety_reduction.py`), 134 kinds come down to 40, within 0.04% of the
cheapest choice of 40.

Not checked: that the rules are the right ones (that a stronger or longer part may replace
another in that use, its fit, weight and stiffness), and the costs, in particular the cost of
keeping a type, which is the user's estimate; that fewer types reduce mistakes is not proved.
For frames, `Frame.StrengthOK.mono` proves that stronger members pass a strength check that
weaker ones passed, under the same forces.
