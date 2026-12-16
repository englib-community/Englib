- `Englib.Core.FixedPoint`: intervals whose ends are integers scaled by `2^p`, rounded outward,
  with a proof for each operation that the true value stays inside (`Fix.mem_add`,
  `Fix.mem_mul`, `Fix.mem_divNat`, …).
- `sin` and `cos` sum their Taylor series on these intervals instead of exact fractions, which
  grew to about 3,000 bits, and compute both from one series (`TrigBounds.sinCos`), once per
  interval (`Formula.sinI`, `Formula.cosI`, equal by definition to the former intervals). The
  theorems `TrigBounds.abs_sin_sub_le` and `abs_cos_sub_le` are unchanged; the bounds are as
  tight as before (about `10⁻¹⁹`) and their numbers stay short. One enclosure of `sin` takes a
  fifth of the time; the slowest `robust` refusal checks in 7 s instead of 24 s.
