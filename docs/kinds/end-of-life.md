# End-of-life certificates

| `kind` | Claim |
|---|---|
| `"end-of-life"` | enough of a product's mass is reused or recycled |

At the end of its life, each part of a product goes one way: reused, recycled, burnt for
energy, or thrown away. A target asks that some share of the mass goes the ways that count.
This check is done on the design, part by part. (`recycling` checks waste streams instead.)

An `end-of-life` certificate gives the mass `unit`, the `target` (a share between 0 and 1), the
routes that `counts` (`reuse`, `recycle`, `energy`, `landfill`), and the `parts`. Each part has
a `name`, a `mass` and a `route`.

**What it proves** (`VerifiedEndOfLife.target_le`): the share of the mass going the ways that
count is at least the target.

**What it does not prove**: that each part really goes that way. That needs a recycler who takes
it. Which routes count, and the target, come from whoever sets the target (a law or a customer).

**Report.**
- A refusal says how far short the design is. It names the fewest parts, heaviest first, that
  would close the gap: `only 79.1% of the mass is reused or recycled, less than the 85% target:
  11.45 kg short. Fix: send these parts a way that counts, or redesign them so they can be:
  "motor" (25 kg, now thrown away)`.
- A pass gives the share and names the heaviest part that does not count.

Schema: [`schemas/end-of-life.schema.json`](../../schemas/end-of-life.schema.json); definitions:
`Englib/Practice/EndOfLife.lean`, `Englib/Cert/Practice/EndOfLife.lean`.
