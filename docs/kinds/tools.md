# Toolkit certificates

| `kind` | Claim |
|---|---|
| `"tools"` | a toolkit turns every fastener, with few different tools |

Each bolt or screw needs one tool size: a spanner as wide as a hex head (16 mm for an M10), or a
hex key for socket-head, button-head and grub screws. A design is easier to build and repair when
a small kit turns all its fasteners.

A `tools` certificate lists `fasteners` (`name`, `thread` such as `M10`, `head`: `hex`,
`hex-din`, `socket`, `button` or `grub`) and, optionally, the `kit` (tools written like
`spanner 16` or `hex key 8`) and `maxTools`, the most different tools allowed.

**What it proves**: every fastener's tool is in the kit (`VerifiedTools.in_kit`), and the design
needs at most `maxTools` different tools (`VerifiedTools.few_tools`). Not checked: room to
reach each fastener with its tool.

**Report.**
- Missing tools are named, with the fasteners that need them. For a hex head, it also says when
  the other hex size (ISO or older DIN) is already in the kit: `Missing: spanner 17 (for motor
  mount: or use the ISO hex size, spanner 16, already in the kit)`.
- Too many tools: the least used tools are named, since changing their fasteners saves a tool.
- A pass lists each tool and how many fasteners use it, and kit tools never used.

**Catalog.** Tool sizes for M1 to M64: the "Spanner (wrench) sizes" table of Wikipedia's "ISO
metric screw thread" page. One cell is left out (socket-head key for M14, which reads the same as
M12). Secondary source, still to be checked against the standards.

Schema: [`schemas/tools.schema.json`](../../schemas/tools.schema.json); definitions:
`Englib/Mechanical/Machine/Tools.lean`, `Englib/Cert/Mechanical/Machine/Tools.lean`.
