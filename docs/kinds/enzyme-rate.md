# Enzyme rate certificates

| `kind` | Claim |
|---|---|
| `"enzyme-rate"` | an enzyme reaction runs at least at a given rate at a substrate concentration, and every higher one |

Michaelis–Menten kinetics give the rate `V_max S / (K_m + S)`
(`Englib.IndustrialBiotech.EnzymeKinetics.Enzyme.rate`), which rises with `S` and stays below
`V_max` (`Enzyme.rate_lt_vmax`). The check is exact; the theorem covers every higher
concentration, and a refusal gives the concentration needed (or says that none reaches it).

**What it does not prove**: no inhibition, no substrate depletion, the enzyme stable; `V_max` and `K_m` measured at the pH
and temperature of use.

Schema: [`schemas/enzyme-rate.schema.json`](../../schemas/enzyme-rate.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/EnzymeKinetics.lean`,
`Englib/Cert/IndustrialBiotech/Enzyme.lean`.

<!-- validity -->
**Range of validity** (`enzyme-rate`). The numbers `vmax`, `km`, `substrate` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
