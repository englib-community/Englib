# Calibration-chain certificates

| `kind` | Claim |
|---|---|
| `"calibration-chain"` | each step of a calibration chain is within its limit |

A workshop gauge is checked against a better gauge. That one was checked against a better one
still, up to a national standard. Each step adds some uncertainty. The steps add up in squares:
after a step, the uncertainty is `√(s₀² + … + sₖ²)`, times a coverage factor (2 for about 95%).

A `calibration-chain` certificate gives `unit`, `coverage` and `steps`, from the reference down.
Each step has a `name`, the uncertainty `u` it adds, and an optional `limit`.

**What it proves** (`VerifiedCalibrationChain.within`): at every step with a limit, the
uncertainty built up so far is within it.

**Report.**
- A fail names the step and what to change: `at "workshop gauge blocks" (step 3), the expanded
  uncertainty is 0.6088 µm, more than the 0.5 µm allowed. Fix: bring the uncertainty this step
  adds down to 0.2447 (now 0.3), or use a better reference before it`. When the earlier steps
  already use up the limit, it says so.
- A pass names the step closest to its limit and the uncertainty at the end of the chain.

**Inputs refused**: a `coverage` that is not positive (with 0, every expanded uncertainty would be
0).

Schema: [`schemas/calibration-chain.schema.json`](../../schemas/calibration-chain.schema.json);
definitions: `Englib/Practice/CalibrationChain.lean`,
`Englib/Cert/Practice/CalibrationChain.lean`.
