# Combustion air certificates

| `kind` | Claim |
|---|---|
| `"combustion-air"` | a burner supplies at least a given ratio of the oxygen needed to burn a fuel completely, so oxygen is left over |

A `combustion-air` certificate claims that a burner supplies at least a given ratio of the oxygen
needed to burn a fuel `CₓHᵧO_z` completely, at least 1 (`Englib.Chemical.Combustion`): one mole of
fuel needs `x + y/4 − z/2` moles of O₂, and with at least that much supplied oxygen is left in the
flue gas. Units: moles per mole of fuel; the ratios have none.

**What it does not prove**: complete burning to CO₂ and H₂O: whether the fuel and air mix well
enough, and the carbon monoxide, soot and NOx formed, are other checks.

**Inputs refused**: a negative `carbon`, `hydrogen`, `oxygenAtoms` or `supplied`.

Schema: [`schemas/combustion-air.schema.json`](../../schemas/combustion-air.schema.json);
authoritative definitions: `Englib/Chemical/Combustion.lean`,
`Englib/Cert/Chemical/CombustionAir.lean`.
