# Model-references certificates

| `kind` | Claim |
|---|---|
| `"model-references"` | the references of a building model hold, and every structural element rests on a foundation through a chain of supports |

A `model-references` certificate lists the elements of a building model and the references
between them. It is exported from the model (an IFC file, a table); the checker never sees the
model. It goes with the `clash` kind, which checks positions. Schema:
[`schemas/model-references.schema.json`](../../schemas/model-references.schema.json); definitions:
`Englib/Building/ModelReferences.lean`, `Englib/Cert/Building/ModelReferences.lean`.

- `elements`: `{id, type}`, with these optional fields:
  - `storey`: the storey the element is on (an element of type `storey`);
  - `host`: the element that hosts it, such as a door's wall;
  - `structural`: load-bearing;
  - `foundation`: a foundation, which must be structural;
  - `supportedBy`: the elements that carry it;
  - `box`: `{lo, hi}`, its bounding box (lowest and highest corners, `[x, y, z]`).
- `hostTypes` (optional): the types that can host. When left out, any type but `storey` can.

**What the checker tests**:
- every reference points to an element in the model. A storey reference points to a storey. A
  host has a type that can host, and is on the same storey as what it hosts;
- only structural elements carry others;
- starting from the foundations, each structural element is carried by one already reached.
  Structural elements never reached have **no load path**, and are refused by name;
- where both have boxes: each support's box touches the box of what it carries, and each
  host's box touches the box of what it hosts (the box test of the `clash` kind).

**What it proves**:
- the references hold (`storey_ok`, `host_ok`, `support_ok`);
- every structural element has a chain of supports down to a foundation (`grounded`);
- with boxes, every support and every host shares a point with what it carries
  (`support_touches`, `host_touches`).

A box only bounds the shape inside it. So when two boxes do not touch, the shapes cannot touch
either, and the refusal is certain. When the boxes touch, the shapes may still not.

**Not checked**:
- that the model was read correctly (the extraction step);
- that the load path is strong enough (that is the structural analysis);
- whether the shapes inside touching boxes really touch.

The Python producers are:
- `model_references_certificate`;
- `model_references_from_ifc`: reads storeys, containment, the walls that host doors and
  windows, `LoadBearing`, footings and piles. It needs the optional package `ifcopenshell`.
  IFC files seldom say which element carries which, so the supports are given separately.

Example: [`model_references_house.py`](../../examples/python/model_references_house.py), a
two-storey frame, also written to IFC and read back when `ifcopenshell` is installed. The
refused versions:
- a storey that does not exist;
- a window on another storey than its wall;
- a beam resting on a partition;
- two beams resting only on each other;
- a column resting on nothing;
- a column said to rest on a beam, but drawn 0.1 m above it.

**Inputs refused**: a model with no element.
