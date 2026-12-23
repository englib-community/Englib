- `float-error-bound`: algorithm `"recurrence"`, the rounding error accumulated by a linear loop
  `x_{t+1} = A x_t + B u_t` (an integrator, a digital filter, a controller with its plant), for
  any inputs within a bound: at every step up to a number of steps, or at every step for ever
  when one step keeps a state bound and the claimed bound (`Float.recErrUp_spec`,
  `VerifiedFloatErrorBound.recurrence`). The Python producer finds such bounds
  (`recurrence_bounds`).
