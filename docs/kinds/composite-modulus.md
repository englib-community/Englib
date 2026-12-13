# Composite stiffness certificates

| `kind` | Claim |
|---|---|
| `"composite-modulus"` | the Reuss estimate of a composite's modulus is at least a value (and the Voigt estimate at most another) |

A composite of phases with volume fractions `φᵢ` (adding up to 1) and moduli `Eᵢ` has two
classical estimates (`Englib.Materials.Composites`): Voigt, `Σ φᵢ Eᵢ` (equal strain, the rule
of mixtures, fibres loaded along their axis) and Reuss, `(Σ φᵢ / Eᵢ)⁻¹` (equal stress, layers
loaded across). The checker proves `minModulus ≤ Reuss ≤ Voigt` and, when `maxModulus` is
given, `Voigt ≤ maxModulus`, exactly. By Hill's theorem (R. Hill, "The elastic behaviour of a
crystalline aggregate", *Proceedings of the Physical Society A* 65(5), 349–354, 1952) the true
modulus of any arrangement lies between the two estimates; that theorem is cited, not
formalised.

The same formulas hold for any property that mixes like a modulus in parallel and in series,
such as thermal or electrical conductivity.

**What it does not prove**: Hill's theorem itself; perfect bonding between the phases; the
fractions and moduli given. The rule of mixtures is often used for any direction: the checker
refuses such a claim when the Reuss estimate is lower.

Schema: [`schemas/composite-modulus.schema.json`](../../schemas/composite-modulus.schema.json);
authoritative definitions: `Englib/Materials/Composites.lean`,
`Englib/Cert/Materials/Composites.lean`.
