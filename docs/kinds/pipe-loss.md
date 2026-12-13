# Pipe loss certificates

| `kind` | Claim |
|---|---|
| `"pipe-loss"` | the head loss of a pipe is within a limit, inside the range of the tests |

A `pipe-loss` certificate gives, in consistent units, `friction` (upper bound of the Darcy friction
factor), `length`, `diameter`, `roughness` (size of the bumps), `speed`, `viscosity` (kinematic),
`gravity`, `allowed` (head loss), `tests` and `conditions`. Schema:
[`schemas/pipe-loss.schema.json`](../../schemas/pipe-loss.schema.json); definitions:
`Englib/FluidThermal/Fluid/Turbulent.lean`, `Englib/Cert/FluidThermal/Fluid/Turbulent.lean`.

**Range.** The parameters `reynolds` and `roughness` (relative to the diameter) of the tests are
always compared with the values computed from the data.

**What it proves** (`VerifiedPipeLoss.loss_le`): the head loss is at most `allowed`, if evidence
shows that in range the friction factor is at most `friction`.
