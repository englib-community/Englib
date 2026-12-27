# Fibre certificates

| `kind` | Claim |
|---|---|
| `"fibre"` | an optical fibre link delivers enough light, with a margin |

A `fibre` certificate gives `power` (dBm), `attenuation` (dB/km), `length` (km), `losses` (dB, splices and connectors), `sensitivity` (dBm) and `margin` (dB). Schema:
[`schemas/fibre.schema.json`](../../schemas/fibre.schema.json).

**What it proves**: the received power is at least the sensitivity plus the margin, also for any shorter link. When it fails, the checker gives the longest link that works.

**Inputs refused**: a negative `length`, `losses` or `margin`.
