# Bone strain zone certificates

| `kind` | Claim |
|---|---|
| `"bone-strain"` | a bone under a stress strains within a band given with the certificate |

A `bone-strain` certificate claims that a bone under a stress strains within the band where it is
maintained (`Englib.Biomedical.Mechanostat`): the strain is `σ / E`, and the zone is `0` below the
band, `1` inside it, `2` above. The band's ends are inputs carried in the certificate. Units: one
stress unit for `σ` and `E`; strains have none.

**What it does not prove**: the band's ends come from the literature cited with them and vary
between bones; the loading history matters too.

Schema: [`schemas/bone-strain.schema.json`](../../schemas/bone-strain.schema.json);
authoritative definitions: `Englib/Biomedical/Mechanostat.lean`,
`Englib/Cert/Biomedical/BoneStrain.lean`.

<!-- validity -->
**Range of validity** (`bone-strain`). The numbers `modulus`, `stress` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
