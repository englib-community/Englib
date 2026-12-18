# Activation times, action potential duration and conduction velocity

| `kind` | Claim |
|---|---|
| `"activation-times"` | the activation times, action potential durations and conduction velocities stated for some voltage traces are those of the traces |

Cardiac simulations are compared with each other and with experiments through a few quantities
read off voltage traces: the **activation time**, the **action potential duration** `APD_x` and
the **conduction velocity**. A wrong threshold, an off-by-one sample, a velocity in the wrong
units or a duration measured from the stimulus instead of the activation makes a comparison
meaningless, and these slips are hard to see in a table. This certificate gives the traces and
the claimed quantities; the checker recomputes them from the samples, exactly.

The definitions (`Englib.Biomedical.ActionPotential`), with the trace interpolated linearly
between samples:

* **activation time**: the first time the trace reaches the threshold from below; every sample
  before it is below. Niederer et al. (Phil. Trans. R. Soc. A 369 (2011) 4331–4351,
  Section 3(f)) use the time the membrane potential passes through 0 mV upon first activation,
  so `"threshold": 0` in mV.
* **`APD_x`**: the first time after the peak (the largest sample) the trace falls to
  `peak − x (peak − rest)`, the resting value being the first sample's, minus the activation
  time; `x = 0.9` for APD90 (ten Tusscher and Panfilov, Am. J. Physiol. 291 (2006)
  H1088–H1100, use APD90 and APD50). Other conventions exist (activation at the steepest
  upstroke, rest taken elsewhere): this one is stated and checked, and a study using another
  must say so.
* **conduction velocity** from point `A` to point `B`: the distance between their positions over
  the difference of their activation times. The checker decides `|c − d / Δt| ≤ tol` exactly,
  with squares, without computing a square root.

```json
{ "kind": "activation-times", "threshold": {"num": 0, "den": 1},
  "tolerance": {"num": 1, "den": 1000000},
  "traces": [ { "name": "P1", "position": [{"num": 5, "den": 1}], "t": [ ... ], "V": [ ... ],
                "activation": {...}, "apd": {"fraction": {"num": 9, "den": 10}, "value": {...}} } ],
  "velocities": [ { "from": "P1", "to": "P2", "value": {...}, "tolerance": {...} } ] }
```

The units are the certificate's: with ms, mV and mm, velocities are in mm/ms (m/s).

**What it proves** (`Cert.VerifiedActivation.activation_within`, `apd_within`,
`velocity_within`): each claimed value is within its tolerance of the quantity computed from the
samples by the definitions above, and the computed activation and repolarization times are the
first crossings of the interpolated trace.

**What it does not prove**: the traces are those of the simulation or the experiment (the
checker trusts them); linear interpolation between samples limits the accuracy to about one
sampling interval on a fast upstroke; the quantities say nothing about whether the model is a
good model of a heart. To compare them with measurements, use
[`validation-comparison`](validation-comparison.md) or [`area-metric`](area-metric.md).

**Example**: `examples/python/cardiac_activation.py`, a 1D cable of an excitable cell model
recorded at three points; a copy stating the velocities with the distance in cm instead of mm is
refused.

Schema: [`schemas/activation-times.schema.json`](../../schemas/activation-times.schema.json);
authoritative definitions: `Englib/Biomedical/ActionPotential.lean`,
`Englib/Cert/Biomedical/ActivationTimes.lean`.
