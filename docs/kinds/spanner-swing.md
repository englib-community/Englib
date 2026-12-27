# Spanner-swing certificates

| `kind` | Claim |
|---|---|
| `"spanner-swing"` | an open-end spanner can swing around each bolt without touching anything |

An open-end spanner turns a nut by swinging through an angle, often 60°. Seen from above, its
handle sweeps a slice of a disc around the bolt. Nothing may stand in that slice.

A `spanner-swing` certificate gives `unit` and:
- `spanners`: `name`, `length` (from the bolt's centre to the far end), `width` (the widest
  part, usually the head);
- `fasteners`: `name`, `x`, `y`, `spanner`, `start` and `finish`: where the handle points at the
  start and at the end of the swing, as `{"x", "y"}` (only the direction counts). The swing is
  the shorter turn between them, less than half a turn;
- `obstacles`: circles `name`, `x`, `y`, `radius`, at the height of the spanner.

**What it proves** (`VerifiedSpannerSwing.room`): along the whole swing, the spanner stays clear
of every obstacle. The spanner is taken as a bar as wide as its widest part, all along.

**How.** Each obstacle is either out of reach, or a straight line is found that keeps it apart
from the slice. The checker finds the line; Lean checks it with exact fractions, no square
roots. Obstacles are sorted along `x` or `y` (whichever spreads them out more), so each bolt is
compared only with the obstacles within reach.

**Report.**
- A fail names each bolt, what is in the way and by how much: `motor foot bolt 1: cable tray
  post is in the way of open-end spanner 13 as it turns (about 32 mm too close)`.
- A pass gives the bolt with the least room.

Spanner sizes come from the maker, in `spanners`. Directions in degrees can be turned into
`start` and `finish` with the Python producer.

**Inputs refused**: a spanner listed twice.

Schema: [`schemas/spanner-swing.schema.json`](../../schemas/spanner-swing.schema.json);
definitions: `Englib/Practice/SpannerSwing.lean`, `Englib/Cert/Practice/SpannerSwing.lean`.
