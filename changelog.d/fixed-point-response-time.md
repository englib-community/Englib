- Control: controllers as implemented. `Control.FixedPoint` and kind `fixed-point-controller`:
  a state feedback computed with integers (quantised readings, integer gains and accumulator,
  rounded command) keeps every state within its bound and every reading and accumulator
  within its integer type, at every step, proved over the reals. `Control.ResponseTime` and
  kind `response-time-jitter`: from a bound on the response time of the control task to the
  delays of the loop (the latest command ready is applied), stable for every sequence of
  response times up to the bound.
