# Reactor conversion certificates

| `kind` | Claim |
|---|---|
| `"reactor-conversion"` | stirred tanks in a row, or a tube, convert at least a share of a reactant (first order reaction) |

A reactant that disappears by a first order reaction (rate constant `k`, 1/s) spends the total
residence time `τ` (s) in the reactor (`Englib.Chemical.Reactor`). With `"reactor": "tanks"`,
`n` equal stirred tanks in a row leave `1 / (1 + k τ / n)ⁿ` of it, exactly. With `"plug"`, a
tube leaves `exp(−k τ)`, bounded exactly from above; the theorem holds for every concentration
profile that obeys the first order law. The certificate claims a conversion of at least
`minConversion` (a fraction).

For the same volume, a tube converts at least as much as tanks in a row, and these at least as
much as one tank (`Reactor.plug_le_tanks`, `tanks_le_stirred`).

**What it does not prove**: one first order reaction (other orders can reverse the comparison),
constant temperature and density, steady state, perfect mixing in each tank and none along the
tube, and the rate constant at the operating temperature, which comes from tests.

Schema: [`schemas/reactor-conversion.schema.json`](../../schemas/reactor-conversion.schema.json);
authoritative definitions: `Englib/Chemical/Reactor.lean`, `Englib/Cert/Chemical/Reactor.lean`.

<!-- validity -->
**Range of validity** (`reactor-conversion`). The numbers `rateConstant`, `residenceTime` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
