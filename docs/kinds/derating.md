# Derating certificates

| `kind` | Claim |
|---|---|
| `"derating"` | every part stays within its derated rating; parts no longer made are flagged |

Designers keep each part well below its rating: for example at most 50% of a resistor's rated
power. The share allowed is the *derating factor*, from the rule they follow (named in `rule`).

A `derating` certificate lists `parts`. Each entry is one rated value of one part: `name`,
`quantity` (such as `"power"`), `unit`, `rating` (from the datasheet), `load` (the worst case
in the design), `factor` (`1/2` = 50%) and optionally `status`: `active`, `nrnd` (not
recommended for new designs) or `obsolete` (no longer made). A part rated for power and voltage
appears twice.

**What it proves**: every load is at most the factor times the rating, so also within the
rating.

**Status.** An `nrnd` or `obsolete` part gives a warning. With `"strict": true` it is refused.

**Parts by number.** Instead of `rating`, give `"part": "1N4004"`: the rating is read from
Englib's catalog of common parts (1N4001–1N4007, 1N4148, BC548, 2N2222A, 2N2907, NE555; units
V, A, W, °C). A part that fails is offered the first part of the same kind that passes:
`D1 (voltage) carries 400 V, more than the 320 V allowed (80% of 400 V). Fix: use a 1N4005
(600 V)`. The proposed part is checked only for the rating that failed: check its others too.
The catalog quotes makers' datasheets through Wikipedia; a real part may differ by maker.

**Second sources.** On a pass, the report names, for each catalog part, another catalog part of
the same kind that passes all of its checks too, as a backup if the first stops being made:
`other catalog parts that also pass: D1 (1N4004): 1N4005, Q1 (BC548): 2N2222A`.

**Report.** On a pass: the part closest to its derated rating. On a fail: each part over it and
the rating needed: `C12 (voltage) carries 15 V, more than the 12.5 V allowed (50% of 25 V) (20%
too high). Fix: a part rated at least 30 V`.

Schema: [`schemas/derating.schema.json`](../../schemas/derating.schema.json); definitions:
`Englib/Practice/Derating.lean`, `Englib/Cert/Practice/Derating.lean`.
