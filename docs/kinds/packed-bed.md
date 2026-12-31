# Packed bed pressure drop certificates

| `kind` | Claim |
|---|---|
| `"packed-bed"` | a fluid crossing a bed of particles loses at most a given pressure (Ergun) |

A fluid of viscosity `μ` and density `ρ` crosses a bed of length `L` made of particles of
diameter `d`, with a void fraction `ε`, at the superficial speed `v` (the flow over the whole
cross-section). Ergun's equation gives the pressure drop per length,
`150 μ (1 − ε)² v / (ε³ d²) + 1.75 (1 − ε) ρ v² / (ε³ d)` (`Englib.Chemical.PackedBed`, with Ergun's
constants 150 and 1.75, as in the public Los Alamos report LA-UR-24-32687, Section 3.5,
Eq. (18)). The certificate claims a pressure drop
of at most `maxPressureDrop`; the check is exact, and the theorem covers every lower speed.

**What it does not prove**: Ergun's equation is empirical; particles of one size (for mixed
sizes, use an equivalent diameter from tests); the void fraction measured for the bed as packed;
an incompressible fluid (for a gas whose pressure changes much along the bed, split the bed).

Schema: [`schemas/packed-bed.schema.json`](../../schemas/packed-bed.schema.json);
authoritative definitions: `Englib/Chemical/PackedBed.lean`, `Englib/Cert/Chemical/PackedBed.lean`.

<!-- validity -->
**Range of validity** (`packed-bed`). The numbers `voidFraction`, `particleDiameter`, `speed`, `density`, `viscosity` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
