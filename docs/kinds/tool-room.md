# Tool-room certificates

| `kind` | Claim |
|---|---|
| `"tool-room"` | a tool fits over each bolt: no obstacle in the way, enough height |

A socket or key must fit over each bolt. Seen from above, the tool takes a circle around the
bolt. It also needs free height above the bolt.

A `tool-room` certificate gives `unit` and:
- `tools`: `name`, `radius` (the circle around the bolt, half the socket's outside diameter),
  `length`;
- `fasteners`: `name`, `x`, `y`, `tool`, `headroom` (the free height above the bolt);
- `obstacles`: circles `name`, `x`, `y`, `radius`, standing in the tool's height range.

**What it proves** (`VerifiedToolRoom.room`): every bolt has the free height its tool needs, and
no obstacle overlaps the tool's circle.

**Large designs.** The obstacles are sorted from left to right. Each bolt is compared only with
the obstacles within its tool's reach. The proof shows the others cannot be too close.

**Report.**
- A fail names each bolt, what is in the way and by how much: `flange bolt 1: bracket is in the
  way of socket 16 (about 2 mm too close)`. A short headroom is named too.
- A pass gives the bolt with the least room.

Englib has no catalog of socket sizes yet: they come from the maker, in `tools`.

**Inputs refused**: a negative `length` of a tool; a tool listed twice.

Schema: [`schemas/tool-room.schema.json`](../../schemas/tool-room.schema.json); definitions:
`Englib/Practice/ToolRoom.lean`, `Englib/Cert/Practice/ToolRoom.lean`.
