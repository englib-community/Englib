- `float-error-bound`: algorithm `"recurrence"` with `contractionSteps` `N`, the rounding error
  of a linear loop that contracts only over several steps (an oscillator, a lightly damped
  closed loop), at every step: the checker computes the powers `Aᵖ` up to `A^N` exactly and
  needs only `|A^N|` to contract (`Float.loopErrUp_spec`, `VerifiedFloatErrorBound.loop`). The
  Python producer finds `N` and the state bound (`loop_bounds`).
