# Feature-control certificates

| `kind` | Claim |
|---|---|
| `"feature-control"` | every GD&T feature control frame of a drawing obeys the rule set given |

A `feature-control` certificate lists the GD&T feature control frames of a drawing and the
datums the drawing defines, as exported from the drawing or the CAD model. It also carries the
**rule set** to check them against. Schema:
[`schemas/feature-control.schema.json`](../../schemas/feature-control.schema.json); definitions:
`Englib/Manufacturing/FeatureControl.lean`, `Englib/Cert/Manufacturing/FeatureControl.lean`.

- `rules`: the rule set. It has these fields:
  - `name`;
  - `sources`: where the rules come from;
  - `reviewed`: whether someone checked them against the standard;
  - `maxDatums` (optional): the most datums one frame may list;
  - `symbols`: `{symbol, datum, basis}`, where `datum` is `required`, `forbidden` or
    `optional`.
- `datums`: the datum letters the drawing defines.
- `frames`: `{id, feature, symbol, tolerance, datums}`, with the datums in order (primary
  first).

**What the checker tests**: every frame uses a symbol of the rule set, has a tolerance above
zero, and lists only datums the drawing defines, none twice, and no more than `maxDatums`. It
lists a datum exactly when the symbol's rule asks for one.

**What it proves**: every frame obeys the rule set given (`frame_ok`). It does **not** prove
that the rule set matches any standard. The report repeats the rule set's sources and says
whether it was reviewed.

**Not checked**: that the frames were read correctly (the extraction step); the tolerance
values; modifiers such as maximum material condition; how the datums are built.

The Python producer is `feature_control_certificate`. Its default rule set,
`GDT_DATUM_RULES`, says which symbols take a datum and allows at most three datums in a frame,
from ISO 1101:2017, Table 2 and 8.2, each rule cited by clause and **not reviewed by an expert**.
Profiles are `optional` (no datum as form, one for orientation or location); position is
`required`, so a pattern positioned without datum (ISO 5458) is refused. ASME Y14.5-2018 differs
(it removed concentricity and symmetry): give another rule set for it. Example:
[`feature_control_bracket.py`](../../examples/python/feature_control_bracket.py), a bracket. The
refused versions:
- flatness with a datum;
- a position with no datum;
- a datum the drawing does not define;
- a datum listed twice;
- a symbol name the rule set does not use;
- four datums in one frame;
- a zero tolerance.

**Inputs refused**: no frame.
