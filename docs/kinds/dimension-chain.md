# Dimension-chain certificates

| `kind` | Claim |
|---|---|
| `"dimension-chain"` | the dimensions of a drawing fix every feature, and never one twice |

A `dimension-chain` certificate lists the dimensions of a part or a plan along one direction, as
exported from a drawing or a CAD model. The checker never sees the drawing itself. Schema:
[`schemas/dimension-chain.schema.json`](../../schemas/dimension-chain.schema.json); definitions:
`Englib/Manufacturing/DimensionChain.lean`, `Englib/Cert/Manufacturing/DimensionChain.lean`.

- `features`: names of faces, edges or hole centres. The first one is the **datum**.
- `dimensions`: `{id, from, to, nominal, lower, upper}`. The position of `to` minus the position
  of `from` is `nominal`, and the real part may be anywhere from `nominal + lower` to
  `nominal + upper`.
- `references` (optional): `{id, from, to, nominal}`, dimensions shown for information only
  (in brackets on a drawing), with no tolerance.
- `requirements` (optional): `{id, from, to, min, max}`, a limit on the distance between two
  features: a fit, a clearance, a wall thickness.
- `unit`, `direction`, `source` (optional): only for messages and the record.

**What the checker tests**, exactly, with fractions:
- starting from the datum, each dimension places one new feature. A dimension between two
  features already placed is **redundant**, and refused (list it under `references` instead). A
  feature that no dimension reaches is **missing**, and refused;
- each reference dimension equals the value the dimensions give;
- for each requirement, the worst-case range (every dimension at the end of its tolerance that
  hurts most) lies inside `[min, max]`.

**What it proves**:
- the dimensions fix every feature (`placed`);
- they never fix one twice: any values at all can be built (`consistent`);
- each reference dimension adds up (`reference_closes`);
- for every part whose dimensions are all within their tolerances, each requirement holds
  (`requirement_holds`).
The worst-case range is also the true one: some part within all its tolerances reaches each end
(`DimChain.Chain.low_attained`, `high_attained`). So a refused requirement can really fail.

**Not checked**: that the data were read correctly from the drawing (the extraction step); that
the limits are the right ones; other directions, angles, form and position tolerances; and
statistical (root-sum-square) stack-up, which is a claim about probabilities, not a guarantee.
No drawing standard is checked: the rule "dimension each feature once" is common drawing
practice, and is stated here only as a mathematical property.

The Python producers are `dimension_chain_certificate` (from Python data),
`dimension_chain_from_csv` (one row per dimension) and `dimension_chain_from_dxf` (the linear
dimensions of a DXF drawing, through the optional package `ezdxf`). Example:
[`dimension_chain_shaft.py`](../../examples/python/dimension_chain_shaft.py): a stepped shaft whose
bearing and gear must fit between a shoulder and a circlip groove, and a floor plan along one
wall. The refused versions have a redundant dimension, a missing one, a stack-up that breaks the
fit, and an overall length that does not add up.
