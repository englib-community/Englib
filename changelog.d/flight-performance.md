- Aerospace: three new kinds. `breguet-range` (an aircraft flies at least a distance, with exact
  logarithm bounds), `orbit-transfer` (the two pushes of a Hohmann transfer fit the push
  available; `Transfer.deltaV`, with `IsEllipse.low_eq` and `high_eq`) and
  `stagnation-temperature` (the air stopped on the nose stays below a limit at every Mach
  number up to the one given). Producers in `englib_cert.flight`, example
  `examples/python/flight_performance.py`.
