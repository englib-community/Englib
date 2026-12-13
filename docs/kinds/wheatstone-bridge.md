# Wheatstone bridge certificates

| `kind` | Claim |
|---|---|
| `"wheatstone-bridge"` | the output of a Wheatstone bridge is between two values |

A bridge supplied with `E` gives `E (R₁ / (R₁ + R₂) − R₄ / (R₃ + R₄))`
(`Englib.OtherEngineering.Wheatstone.out`); it is balanced exactly when `R₁ R₃ = R₂ R₄`
(`Wheatstone.balanced_iff`). The check is exact.

**What it does not prove**: an ideal voltmeter (no current drawn) and leads of no resistance; the resistances at the
temperature of use.

Schema: [`schemas/wheatstone-bridge.schema.json`](../../schemas/wheatstone-bridge.schema.json);
authoritative definitions: `Englib/OtherEngineering/Wheatstone.lean`,
`Englib/Cert/OtherEngineering/Wheatstone.lean`.
