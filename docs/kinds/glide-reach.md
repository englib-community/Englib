# Glide reach certificates

| `kind` | Claim |
|---|---|
| `"glide-reach"` | an aircraft without power reaches a landing site from a height, and from any greater height |

A `glide-reach` certificate claims that an aircraft without power, at a height `h` with a glide
ratio `E`, reaches a landing site at the distance `d`, and so from any greater height
(`Englib.Aerospace.Glide`): in still air it glides `h E`. Units: one length unit for the height and
the distance; the glide ratio has none.

**What it does not prove**: still air only: a headwind or sinking air shortens the glide. The glide
ratio is the aircraft's best one at the speed flown; turns, flaps and the landing pattern take
height too.

Schema: [`schemas/glide-reach.schema.json`](../../schemas/glide-reach.schema.json);
authoritative definitions: `Englib/Aerospace/Glide.lean`,
`Englib/Cert/Aerospace/GlideReach.lean`.

<!-- validity -->
**Range of validity** (`glide-reach`). The numbers `glideRatio` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
