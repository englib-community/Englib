# Stress shielding certificates

| `kind` | Claim |
|---|---|
| `"implant-share"` | a bone with an implant alongside still carries at least a share of the load |

An `implant-share` certificate claims that a bone with an implant alongside still carries at least a
share of the load (`Englib.Biomedical.StressShielding`): parallel members share the load in
proportion to `E A`, and a stiffer implant takes more. Units: one modulus unit and one area unit.

**What it does not prove**: members bonded side by side under an axial load; how much load a bone
needs is a clinical question.

Schema: [`schemas/implant-share.schema.json`](../../schemas/implant-share.schema.json);
authoritative definitions: `Englib/Biomedical/StressShielding.lean`,
`Englib/Cert/Biomedical/ImplantShare.lean`.
