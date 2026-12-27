# Clash certificates

| `kind` | Claim |
|---|---|
| `"clash"` | the list of clashes of a building model is exactly right |

A `clash` certificate gives the lowest (`lo`) and highest (`hi`) corners of boxes, three coordinates
each, and the list `clashes` of pairs of box numbers (from 0). Schema:
[`schemas/clash.schema.json`](../../schemas/clash.schema.json).

**What it proves**: the list is exactly right: two boxes not listed share no point, and two boxes
listed share one. Boxes are only the bounding boxes of the real elements.

**Inputs refused**: a model with no box.
