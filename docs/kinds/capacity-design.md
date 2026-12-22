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

Not checked: the free bodies (that each demand is the right linear function of the fuse forces);
the overstrength and resistance factors and which parts a design must protect, which are the
code's (cite issuer, edition and clause); that the overstrength covers the real strength of the
fuses (evidence); and that the real system forms the intended mechanism (higher modes,
hardening, the loading path, dynamics). For plane frames, `frame-ductile` checks the shear of
each member and the strong-column rule at each joint directly from the frame.
