- Networks that survive k failures. `Practice.FailureTolerance`: with `k + 1` routes from a
  source to a target that share no link (no part between the ends), any `k` failed links
  (parts) leave a route; every route uses an element of a cut. New kind `failure-tolerance`
  (the tolerance is exact when a cut of `k + 1` elements is given). Python:
  `failure_tolerance` (unit-capacity maximum flow: routes and a smallest cut),
  `failure_tolerance_certificate`; example `failure_tolerance.py`.
