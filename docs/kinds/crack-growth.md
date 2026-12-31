# Crack growth certificates

| `kind` | Claim |
|---|---|
| `"crack-growth"` | a crack that grows by Paris' law does not pass a critical size within a number of cycles, for every value of the inputs in their ranges |

A `crack-growth` certificate gives a crack, the law of its growth and ranges for what is not known
exactly. The checker proves how many cycles the crack needs at least to reach a critical size.

**The law.** In one cycle the crack of size `a` grows by `C ΔK^m`, with `ΔK = Y ΔS √(π a)`, the range of
the stress intensity (Paris' law; see D. Roylance, *Fatigue*, MIT course 3.11, 2001,
[free PDF](https://web.mit.edu/course/3/3.11/www/modules/fatigue.pdf)). The fields:
- `geometry`: the factor `Y`, a number or a formula tree as in [`robust`](robust.md) certificates, which may
  read a table of points or a curve. Input 0 is the crack size; `inputs`, with their ranges, are
  numbered from 1. Outside a table the growth is refused, never guessed.
- `stressRange`, `constant` (`C`), `exponent` (`m`) and `firstSize`: ranges `[least, greatest]`.
- `criticalSize`, and the number of `cycles` claimed.
- `maxStress` (a range) and `toughness`, optional: the greatest stress intensity `Y S √(π a)` must also stay
  within the toughness, up to the critical size.
- `step`: the width of the steps of the sum, as a share of the crack size (1/200 if left out).

**Units.** One unit of length for all sizes and for the growth that `C` gives, and `ΔK` in the unit of
stress times the root of that same length. `C` for `ΔK` in MPa √m with a growth in mm must be converted
first. The checker cannot see a wrong unit.

**What it proves**
- `VerifiedCrackGrowth.size_le`: take any sequence of sizes, one per cycle, that starts in `firstSize`,
  does not shrink, and grows in each cycle by at most the law, for some values of the inputs in their
  ranges. The values may change from cycle to cycle: the stress range of each cycle may be any in
  `stressRange`. After each of the `cycles`, the size is at most `criticalSize`.
- `VerifiedCrackGrowth.cycles_le_integral`: for fixed values, the integral of `da / (C ΔK^m)` that
  textbooks use is at least `cycles`.
- `VerifiedCrackGrowth.intensity_le`: the formula has its usual meaning at every size, and the greatest
  stress intensity is within the toughness.
- `VerifiedCrackGrowth.exists_history`: there is such a crack, so the claim is not empty.

**How.** The sizes are cut into small steps. On each, interval arithmetic gives a bound of the growth in
one cycle for every value of the inputs; the width over the bound is a number of cycles that the
crack needs. The bound is not allowed to fall from one step to the next, so a cycle that crosses
the end of a step is counted rightly. If the geometry factor falls as the crack grows, this makes
the result smaller than it could be, never wrong.

**A refusal** that starts with `not proved` says how many cycles are proved. This number is a little below
the integral at the worst end of each range (about 1 % at the default step and an exponent of 3); a
smaller `step` brings it closer. A claim above the integral is false for the worst crack; one
between the two numbers only needs a smaller step.

**What it does not prove**: that the crack follows the law. The constants hold for a material, an
environment and a ratio of least to greatest stress; small cracks can grow faster than the law says.
A crack that waits after an overload, or stops below a threshold, is slower: this makes the
result safe. The first size is evidence: usually the largest crack that an inspection can miss.
Sudden growth at one load is [`crack`](crack.md).

Schema: [`schemas/crack-growth.schema.json`](../../schemas/crack-growth.schema.json); definitions:
`Englib/Materials/CrackGrowth/Defs.lean`, `Englib/Materials/CrackGrowth.lean`,
`Englib/Cert/Materials/CrackGrowth.lean`.

**Cost.** Linear in the number of steps. Measured with one thread on a geometry factor read in a table: 507
steps take 0.5 s of CPU time, 2528 steps 2.3 s, with less than 30 MB of memory.

**Producer.** `crack_growth_certificate` in `python/englib_cert/crack_growth.py`; `crack_growth_cycles` computes
the integral in floating point. Example: `examples/python/crack_growth.py`.

<!-- validity -->
**Range of validity** (`crack-growth`). The numbers `toughness` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
