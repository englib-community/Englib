# Capacity design certificates

| `kind` | Claim |
|---|---|
| `"capacity-design"` | every protected part holds whatever the fuses carry up to their overstrength, so the fuses give way first |

A `capacity-design` certificate gives the `fuses`, the parts chosen to give way first (plastic
hinges, braces, links, bolts, electrical fuses), each with a unique `name`, its `strength`, its
strength the other way (`reverse`, a magnitude, default `strength`) and an optional
`overstrength` factor (default the certificate's `overstrength`, at least 1). It gives the
protected `parts`, each with its `demand`, a list of terms `{"fuse", "factor"}` (the demand per
unit force of that fuse, from the equilibrium of a free body or a code's formula), the demand
from `other` actions the fuses do not limit (gravity; default 0), its `strength` and `reverse`,
or `"oneSided": true` for no limit the other way. The terms list their fuses in the order of
`fuses`, each once.
**Inputs refused**: no protected part; an amplification `factor` or `cap` that is not positive; a
constraint with `lower` above `upper`, which no forces satisfy.

Schema: [`schemas/capacity-design.schema.json`](../../schemas/capacity-design.schema.json);
definitions: `Englib/Core/Reliability/Hierarchy.lean`,
`Englib/Cert/Core/Reliability/Hierarchy.lean`.

For each part, the checker takes the largest and smallest demand with every fuse anywhere
between its strengths times its overstrength (each term at one end of its fuse's range).
**What it proves** (`VerifiedCapacityDesign.within_parts`): whatever forces the fuses carry
within their overstrength, every protected part stays within its strengths; so the fuses can
all reach their strength with every protected part holding
(`VerifiedCapacityDesign.fuses_reach`). The check is exact: a refused part fails for some fuse
forces within the overstrength (`Hierarchy.Design.exists_fails`), so a refusal is never only
the check's caution.

A member under axial force `N` and moment `M` together (a column) is checked against a polygon
inside its interaction domain: each side `a N + b M ≤ c` is a one-sided part whose demand
combines the terms of `N` and `M` (Python: `interaction_parts`). The polygon is the user's: from
a cited code's interaction formula, or from points of the section's domain (`rc-interaction`).

**Amplified demands** (optional `amplified`). Seismic codes often protect a part by
amplifying the seismic part of its demand by the ratio Ω of the strength of the fuses of a group
to their design forces. Each group gives a `factor` `k`, its `fuses` (`{fuse, force F,
offset F0}`, `F0` the part of `F` from gravity, default 0), the `parts` it protects
(`{part, base D0, load D1, factor}`, `part` the name of a part of `parts` whose strengths are
used, `factor` overriding `k`), and optionally `overstrength` (each fuse's resistance `R`
includes its overstrength factor), `omegaMin` and `cap`. The checker computes exactly
`Ω = min (R − F0) / F` over the fuses with `F > 0` (refused if there is none), and checks
`D0 + min(k · max(Ω, omegaMin), cap) · D1` against each part's strengths
(`VerifiedCapacityDesign.groups_hold`, `Hierarchy.omegaOf_le`, `Hierarchy.omegaOf_attained`).
A side of an interaction domain takes its `base` and `load` already combined (`a N + b M`). The
formula, the factors and which parts a group must protect are the code's: cite issuer, edition
and clause. A part checked only by a group can have an empty `demand`.

**States** (optional `states`). By default the parts are checked for every combination of fuse
forces within the overstrength. With `states` (`[{name, forces: {fuse: force}}]`, a fuse left
out carrying 0), they are checked only at the given states, each within the overstrength
(`VerifiedCapacityDesign.states_hold`): a weaker claim, for the states of the intended
mechanism. The report says which claim was proved.

**Constraints** (optional `constraints`, not with `states`). Often the fuses cannot all take
their worst ends at once: an equilibrium ties them together (the braces of a storey carry the
storey shear), a mechanism fixes their ratios, an analysis bounds a sum. Each constraint is
`{name, terms: [{fuse, factor}], lower, upper}` (either limit optional) and means
`lower ≤ Σ factor · force ≤ upper`. The parts are then checked over the fuse forces within the
overstrength that satisfy every constraint (`VerifiedCapacityDesign.constrained_parts`). The
largest demand over these forces is a linear program, and each part gives the proof as
`multipliers` of the constraints, `{"upper": [{constraint, multiplier}], "lower": [...]}`: the
checker writes the demand as `Σ y · (constraint) + (what is left)`, bounds the first sum by the
constraints' limits (a positive multiplier uses the upper limit on the upper side, a negative
one the lower limit) and what is left by the fuses' ranges, all in exact arithmetic. Any
multipliers give a valid bound; an optimal dual solution gives the best one (Python:
`constraint_multipliers`, with SciPy, fills in the multipliers a part does not give). A part
without multipliers, or without those of one side, has the multipliers `0` on that side: its
demand is bounded by the fuses' ranges alone, as without constraints (the box bound). A refusal
here means "not proved with these multipliers", not that the part fails: its message starts with
`not proved: ` and the JSON line of `englib-check --json` has `"outcome": "not-proved"` (any
other refusal: `"refused"`). The constraints are
assumptions, listed in the report: forces that break one are not covered.

**Columns** (optional, for large designs). `demandMatrix` (one row per part, one column per
fuse in the order of `fuses`, `0` for no term), `constraintMatrix` (one row per constraint) and
`multiplierMatrix` (`{"upper": ..., "lower": ...}`, one row per part, one column per constraint,
`0` for none) give the same data as the parts' `demand`, the constraints' `terms` and the
parts' `multipliers`, which are then left out. Large matrices can be array files
(`with_array_files` in Python).

Not checked: the free bodies (that each demand is the right linear function of the fuse forces);
the overstrength and resistance factors and which parts a design must protect, which are the
code's (cite issuer, edition and clause); that the overstrength covers the real strength of the
fuses (evidence); and that the real system forms the intended mechanism (higher modes,
hardening, the loading path, dynamics). For plane frames, `frame-ductile` checks the shear of
each member and the strong-column rule at each joint directly from the frame.
