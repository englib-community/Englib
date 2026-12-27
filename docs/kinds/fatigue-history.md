# Fatigue history certificates

| `kind` | Claim |
|---|---|
| `"fatigue-history"` | the fatigue damage of an irregular load history, by the rainflow count and Miner's rule, is within a limit, for every stress per unit of load in a range |

A `fatigue-history` certificate gives the loads that a part sees and a curve of cycles to failure
(S–N curve). The checker counts the cycles itself, adds their damages, and proves that the sum stays within the
limit for every value of the stress per unit of load in its range.

**The history.** `loads` are the values in order: peaks and valleys, or every sample of a record (the
checker finds the turning points). They may be in a NumPy file (see
[arrays in files](../certificate-format.md)). With `repeats`, the history repeats that many times, end
to start; without it, it happens once. `scale` is the least and the greatest stress for one unit of
load (`[1, 1]` if left out: the loads are stresses).

**The curve.** `curve.stress` says whether it is drawn against the stress `"range"` of a cycle (greatest
minus least) or its `"amplitude"` (half of it): confusing them changes the life by a factor of 8 at slope
3. Then either
- `constant` C, `slope` m (a whole number) and `range`: the life is `C / S^m` between the two
  stresses of `range`; or
- `points`: pairs `[stress, life]` with rising stress, joined by straight lines in logarithmic
  scales. The life must fall at least as fast as `1 / S`.

A cycle above the curve is refused: the curve says nothing there. `belowCurve` says what a cycle below
the curve does: `"as-least"` gives it the damage of the least stress of the curve (safe for every curve
that rises with the stress), `"no-damage"` none (the least stress is an endurance limit: this is
evidence that you supply).

**The mean stress.** `meanStress` is `"none"` or `"goodman"`. With `"goodman"`, a cycle of amplitude `a` and mean
stress `M > 0` counts as one of amplitude `a / (1 − M / strength)`; a mean stress below 0 gives no
benefit. With the tensile strength this is the Goodman line; other lines of the same form use
another stress in its place (the yield stress: Soderberg).

**The count.** The four-point rainflow method. In the list of turning points, while a step is not
larger than the step before it and the step after it, its two points form a full cycle and are
taken out. The steps that are left (the residue) count as half cycles. A history that repeats is
first arranged to start and end at its greatest load; its largest cycle is then two halves.
The method, the residue and the arrangement are described in S. Füser, *Graphical Rainflow Counting*,
HAW Hamburg, 2023, section 1
([free PDF](https://oa.tib.eu/renate/bitstreams/c138dc60-2206-47b7-8035-311e2dbedf66/download)).

**What it proves**
- `VerifiedFatigueHistory.damage_le`: for every stress per unit of load in its range, the damage of all
  repeats (one over the life for each full cycle, half of it for each half cycle) is within `limit`. The
  life is that of the curve over the real numbers, with the logarithmic lines between its points.
- `VerifiedFatigueHistory.inside`: every cycle is inside the curve, and its mean stress below `strength`.
- `Rainflow.count_perm`: every turning point is counted exactly once. `Rainflow.turning_changes`: every
  turning point between two others is a peak or a valley.
- `FatigueHistory.Data.damage_mono`: the damage grows with the stress per unit of load, so its greatest
  value decides.

Between two points, the checker cuts the line in 16 parts and reads the damage by straight lines
between the cuts, which lie above the curve (`Curve.damage_le_perCycle`). The damage it reports is
therefore a little too high: by at most 1 % for lines of slope up to 5 between points whose stresses
are within a factor of 2.

**What it does not prove**: that a part survives. Miner's rule is a model: it adds the damages whatever
the order of the cycles. It is quite easy to apply, and to be viewed with doubt (D. Roylance, *Fatigue*,
MIT course 3.11, 2001,
[free PDF](https://web.mit.edu/course/3/3.11/www/modules/fatigue.pdf)). The curve must hold for the
part (surface, welds, notches, size, environment, scatter of the tests), and the history must hold
every load. One stress is followed, in one direction: no cycles of several stresses that vary
independently, no local yielding. A slope that is not a whole number can be given by points. The
check of a list of cycles that is already counted is [`fatigue`](fatigue.md).

Schema: [`schemas/fatigue-history.schema.json`](../../schemas/fatigue-history.schema.json); definitions:
`Englib/Materials/Rainflow/Defs.lean`, `Englib/Materials/FatigueHistory.lean`,
`Englib/Cert/Materials/FatigueHistory.lean`.

**Cost.** Linear in the number of loads. Measured with one thread, the loads in a `float64` file: 1 000 000 loads
(250 000 cycles) take 6.6 s of CPU time with a power law, 8.6 s with 14 points, and 250 MB of memory.

**Producer.** `fatigue_history_certificate` in `python/englib_cert/fatigue_history.py`;
`rainflow_cycles` lists the cycles, `fatigue_history_damage` estimates the damage in floating point.
Example: `examples/python/fatigue_history.py`.
