# Steam generator certificates

| `kind` | Claim |
|---|---|
| `"steam-generator"` | enough heat is transferred, inside the range of the tests |

A `steam-generator` certificate gives `flow` (heat capacity flow), `conductance`, `hot`,
`saturation` and `needed` (heat), in consistent units, with `tests` (a list of lists of named
parameters) and `conditions` (other parameters of the use). Schema:
[`schemas/steam-generator.schema.json`](../../schemas/steam-generator.schema.json); definitions:
`Englib/Resources/Nuclear/SteamGenerator.lean`,
`Englib/Cert/Resources/Nuclear/SteamGenerator.lean`.

**Range.** `flow`, `conductance`, `hot` and `saturation` are compared with the tests using the
values of the calculation; `conditions` may add parameters but not replace these. Every
test must therefore record them. Outside the tests: refused.

**What it proves** (`VerifiedSteamGenerator.le_heat`): the heat of the model is at least
`needed`. That the model is right in the tested range is evidence.
