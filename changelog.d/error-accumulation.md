- New kind `error-accumulation`: an error carried from step to step of a repeated computation
  (an iteration, a recursion, a time-stepping or feedback loop), amplified by at most `L` and
  increased by at most `δ` per step, stays within a bound over a number of steps, or for ever
  when `L < 1` (`Englib.Core.Accumulation`, `VerifiedErrorAccumulation.le`).
