# Sliding window certificates

| `kind` | Claim |
|---|---|
| `"link-window"` | a data link with a sliding window is busy at least a given share of the time |

A sender may have `W` frames waiting for acknowledgement; with `a` the one-way propagation delay
over the time to send one frame, the link is busy `min 1 (W / (1 + 2a))` of the time
(`Englib.Communications.Window`). The certificate claims at least `minUtilization`; the check is
exact. With a claim of 1, the theorem gives `W ≥ 1 + 2a` (`Window.full_iff`); a refusal gives
the window needed.

**What it does not prove**: no errors and no retransmissions; acknowledgements of negligible
size; the delay and frame time given.

Schema: [`schemas/link-window.schema.json`](../../schemas/link-window.schema.json);
authoritative definitions: `Englib/Communications/Window.lean`,
`Englib/Cert/Communications/Window.lean`.
