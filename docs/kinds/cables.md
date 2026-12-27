# Cable voltage-drop certificates

| `kind` | Claim |
|---|---|
| `"cables"` | every circuit stays within its voltage-drop limit |

A `cables` certificate gives, for each circuit, `resistivity` (Ω mm²/m at the working temperature),
`length` (m), `current` (A), `area` (mm²) and `maxDrop` (V). Single phase, out and back: the drop is
`2 L I ρ / A`. Schema: [`schemas/cables.schema.json`](../../schemas/cables.schema.json).

**What it proves**: every circuit is within its limit, also for any shorter length or smaller
current; when it fails, the checker gives the smallest section that would pass.

**Inputs refused**: a negative `length` or `current`.
