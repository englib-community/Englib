# Mix-up certificates

| `kind` | Claim |
|---|---|
| `"mix-ups"` | no part fits another's place, none goes in the wrong way round |

Two plugs that look the same can be swapped by mistake. So can two parts with the same shape.
A part whose direction matters can go in the wrong way round. This check catches both, at
design time.

A `mix-ups` certificate lists `parts`. List each different part once; identical parts are one
entry. Each part has:
- `name`;
- `fit`: what decides where it fits. For a plug: its family, pin count and coding (`DT 2-pin,
  key A`). For a part: its shape or seat;
- `way`: `any` (works either way round), `keyed` (fits one way only), or `unkeyed` (its
  direction matters, but nothing stops the wrong way).

`zones` (optional) groups the parts a fitter can reach from the same spot, such as an engine bay
or a cabinet. Parts in different zones may share a fit. Without zones, all parts are in one
zone.

**What it proves.**
- In each zone, two parts with the same fit are the same part, so no part fits another's place
  (`VerifiedMixUps.no_swap`).
- Every part works either way round or fits one way only (`VerifiedMixUps.right_way`).

**What it does not prove**: that a fit key really keeps other parts out. The fit keys come from
the designer.

**Report.** A refusal names each problem and its fix: `in "engine bay", "oil sensor plug" and
"water sensor plug" have the same fit (DT 2-pin, key A): one can go in the other's place. Fix:
give one of them a different coding, pin count or shape`.

Schema: [`schemas/mix-ups.schema.json`](../../schemas/mix-ups.schema.json); definitions:
`Englib/Practice/MixUps.lean`, `Englib/Cert/Practice/MixUps.lean`.

**Inputs refused**: an empty list of zones.
