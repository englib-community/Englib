# Beam certificates

| `kind` | Claim |
|---|---|
| `"beam"` | bending stress and deflection stay within limits |

A `beam` certificate gives, in consistent units, `support` (`"simple"`: two supports, point load
at mid span; `"cantilever"`: held at one end, point load at the other), `span`, `uniform` (load
per unit length), `point`, `modulus` (Young), `inertia`, `fibre` (distance from the axis to the
farthest fibre), and the limits `stress` and `deflection`. The checker computes the bounds
itself. Schema: [`schemas/beam.schema.json`](../../schemas/beam.schema.json); definitions:
`Englib/Civil/Beam/Design.lean`, `Englib/Cert/Civil/Beam/Design.lean`.

**What it proves** (`VerifiedBeam.simple`, `VerifiedBeam.cantilever`): in Euler-Bernoulli theory,
stress and deflection are within the limits along the beam (on half of it for `"simple"`, the
other half being symmetric). Not checked: shear, sideways and local buckling, supports.

**Steel profiles by name.** Instead of `inertia` and `fibre`, give `"profile": "IPE 240"`.
Englib knows IPE 80–600, HEA 100–1000 and HEB 100–1000. It takes the section from its
catalog, in mm, so give the other values in N and mm.
- A beam that fails gets the lightest profile of its series that passes: `Fix: use IPE 220
  (26.2 kg/m)`.
- A beam that passes is told of a lighter one that would also pass: `IPE 300; a lighter
  profile that also passes: IPE 220 (26.2 kg/m instead of 42.2)`.
- Either way, a lighter profile of another series is named too: `Fix: use HEB 160
  (42.6 kg/m); lighter in another series: IPE 220 (26.2 kg/m)`. A wide flange can still be
  the better choice (less height, sideways stability), which this check does not weigh.
