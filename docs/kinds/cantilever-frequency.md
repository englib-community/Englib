# Cantilever frequency certificates

| `kind` | Claim |
|---|---|
| `"cantilever-frequency"` | a beam fixed at one end (an AFM tip, a MEMS resonator) vibrates at least at a given frequency |

The square of the angular frequency of a beam fixed at one end is `E t² / (4 a ρ L⁴)` (stiffness
of the tip over the moving mass; `Englib.Nanotechnology.Cantilever.freqSq`), with `a` the share
of the mass moving with the tip; the width does not matter (`Cantilever.freqSq_eq`). The
certificate claims a frequency `f` in Hz; the check compares `(2 π f)²` with `π` bounded above,
so it is exact.

**What it does not prove**: a simple beam model with the share of moving mass given (about a
quarter for the first mode); air, surface forces, coatings and quantum effects are not
included.

Schema: [`schemas/cantilever-frequency.schema.json`](../../schemas/cantilever-frequency.schema.json);
authoritative definitions: `Englib/Nanotechnology/Cantilever.lean`,
`Englib/Cert/Nanotechnology/Cantilever.lean`.
