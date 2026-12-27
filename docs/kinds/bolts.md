# Bolt certificates

| `kind` | Claim |
|---|---|
| `"bolts"` | standard bolts, named as sold (M12, class 8.8), hold a pull |

A `bolts` certificate names the bolts the way they are sold: `thread` (`"M12"`, or
`"M12x1.25"` for a fine pitch), `class` (`"8.8"`), `count`, the `load` pulling along them (N)
and the `safetyFactor` from the rule followed (named in `rule`). Thread and class must be in
Englib's catalogs.

**What it proves**: the load is at most `count × stress area × yield strength / safety
factor`, with the stress area `π/4 (d − 0.9382 P)²` from the catalog's diameter and pitch.
Tension only, shared equally: no shear, bending, prying, fatigue, nut or thread stripping.

**Report.** On a fail, three real choices that hold:
`Fix: 4 × M16 class 8.8 or 4 × M12 class 10.9 or 5 × M12 class 8.8`. Fixes use first-choice
sizes. On a pass, the share used and a smaller size that would also hold. A size that does not
exist is refused with its neighbours: `"M13" is not a standard metric thread; the nearest
standard sizes are M12 and M14`.

**Catalogs.** Thread sizes and pitches: ISO 261/262 as listed on Wikipedia. Strength classes:
read from their names (class `a.b`: tensile `100a` MPa, yield `10ab` MPa), the common rule;
the standard's minimums differ slightly for some sizes. Both are marked as secondary sources,
still to be checked against the standards.

**Inputs refused**: a negative `load`.

Schema: [`schemas/bolts.schema.json`](../../schemas/bolts.schema.json); definitions:
`Englib/Mechanical/Machine/Fasteners.lean`, `Englib/Cert/Mechanical/Machine/Bolts.lean`.
