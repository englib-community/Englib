# Brittle part survival certificates

| `kind` | Claim |
|---|---|
| `"weibull-survival"` | a brittle part under a uniform stress holds with at least a given chance (Weibull) |

Ceramics and glass break at their largest flaw, so a bigger part is weaker. Weibull's law gives
the chance that a volume `V` holds a stress `σ`: `P = exp(−(V / V₀) (σ / σ₀)ᵐ)`
(`Englib.Materials.Ceramics.survive`), where the reference volume `V₀`, the reference stress
`σ₀` and the Weibull modulus `m` (a whole number here) come from tests on many samples. The
certificate claims a chance of at least `minSurvival`; the checker bounds the exponential
exactly from below. The theorem covers any smaller volume and lower stress too, and a part made
of pieces holds when all its pieces hold (`Ceramics.survive_add`).

**What it does not prove**: the same stress in the whole volume (otherwise use the highest
stress, which is on the safe side); flaws spread through the volume (for surface flaws, use
areas instead of volumes, with constants from matching tests); the constants of the material,
which come from tests; slow crack growth over time, not included.

Schema: [`schemas/weibull-survival.schema.json`](../../schemas/weibull-survival.schema.json);
authoritative definitions: `Englib/Materials/Ceramics.lean`, `Englib/Cert/Materials/Ceramics.lean`.

<!-- validity -->
**Range of validity** (`weibull-survival`). The numbers `referenceVolume`, `referenceStress`, `volume`, `stress` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
